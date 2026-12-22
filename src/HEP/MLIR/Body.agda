{-# OPTIONS --without-K --safe #-}

-- The parts of a `fold` as terms of the free category, and the printer of its
-- loop. They are lowered into the same signature as the rest of a kernel and
-- printed by the same block printer; only the `scf.for` around them is written
-- here.
module HEP.MLIR.Body where

open import Data.Bool.Base using (Bool; true; false; if_then_else_)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.List.Base using (List; []; _∷_; upTo; foldr; zipWith) renaming (map to mapˡ; _++_ to _++ˡ_)
open import Data.Nat.Base using (ℕ; zero; suc; _∸_; _≡ᵇ_)
open import Data.Nat.Show using (show)
open import Data.Product.Base using (_,_)
open import Data.String.Base using (String; _++_; intersperse)

open import Syntax.Ty using (Ty; Obj; 𝟙; ‵_; ⟨⟩; _,_) renaming (_×_ to _×ₒ_)
open import Codegen.Emit using (PrintGen; Names; names; module Emit)

open import HEP.DSL.Types
open import HEP.DSL.Analysis
open import HEP.MLIR.Sig
open import HEP.MLIR.Update
open import HEP.DSL.Variations using (Universe)
open import HEP.Backend.Plan using (Plan; nVarSlots; nHistSlots; nBinSlots)
open import HEP.Core.Program using (Summary; Site; Program)
open import HEP.Core.Resolve using (resolve)
open import Syntax.Free ΣHEP using (_⇒_; id; _∘_; gen; !; π₁; π₂; ⟨_,_⟩)
open import Codegen.Block ΣHEP using (ext; ε)
open import Codegen.Functor ΣHEP using (emit)
open import Codegen.CSE ΣHEP eqHEP using (cseC)

------------------------------------------------------------------------
-- Pieces shared with the event-level lowering
------------------------------------------------------------------------

loadCol : (w : Width) (τ : BTy) → String → IDX ⇒ ValObj w τ
loadCol w num  name = gen (loadNum w name)
loadCol w bool name = gen (loadMask w name)

select : ∀ {A} (w : Width) (τ : BTy)
       → A ⇒ MaskObj w → A ⇒ ValObj w τ → A ⇒ ValObj w τ → A ⇒ ValObj w τ
select w num  c t f = gen (selectF w) ∘ ⟨ c , ⟨ t , f ⟩ ⟩
select w bool c t f = gen (selectI w) ∘ ⟨ c , ⟨ t , f ⟩ ⟩

------------------------------------------------------------------------
-- Expressions about one object, whatever their columns are read from
------------------------------------------------------------------------

-- `load` reads a column; there are no collections, so no folds.
module Lower {A : Obj} {Δ : Schema}
             (load : ∀ {τ} → Ref Δ (val τ) → A ⇒ ValObj one τ)
             (flat : ∀ {gs} → Ref Δ (objs gs) → ⊥) where

  lowerOne : ∀ {τ} → Expr Δ τ → A ⇒ ValObj one τ
  lowerOne (col r)         = load r
  lowerOne (lit d)         = gen (constF one d) ∘ !
  lowerOne (litB b)        = gen (constB one b) ∘ !
  lowerOne (add a b)       = gen (addF one) ∘ ⟨ lowerOne a , lowerOne b ⟩
  lowerOne (mul a b)       = gen (mulF one) ∘ ⟨ lowerOne a , lowerOne b ⟩
  lowerOne (ge a b)        = gen (cmpGeF one) ∘ ⟨ lowerOne a , lowerOne b ⟩
  lowerOne (eqN a b)       = gen (cmpEqF one) ∘ ⟨ lowerOne a , lowerOne b ⟩
  lowerOne (andB a b)      = gen (andI one) ∘ ⟨ lowerOne a , lowerOne b ⟩
  lowerOne (orB a b)       = gen (orI one) ∘ ⟨ lowerOne a , lowerOne b ⟩
  lowerOne (notB a)        = gen (notI one) ∘ lowerOne a
  lowerOne (ite {τ} c t f) = select one τ (lowerOne c) (lowerOne t) (lowerOne f)
  lowerOne (varied v a b)  = lowerOne a                 -- already resolved
  lowerOne (fold c _ _ _ _) = ⊥-elim (flat c)

  lowerTup : ∀ {fs} → Exprs Δ fs → A ⇒ TupObj fs
  lowerTup done         = !
  lowerTup (_ ≔ e ⨾ es) = ⟨ lowerOne e , lowerTup es ⟩

------------------------------------------------------------------------
-- Items, start and step
------------------------------------------------------------------------

loadObj : (τ : BTy) → String → String → IDX ⇒ ValObj one τ
loadObj num  c f = gen (loadObjNum c f)
loadObj bool c f = gen (loadObjMask c f)

-- One component of a tuple.
proj : ∀ {fs τ} → Ref (vars fs) (val τ) → TupObj fs ⇒ ValObj one τ
proj {[]}     ()
proj {_ ∷ _} here      = π₁
proj {_ ∷ _} (there r) = proj r ∘ π₂

-- A column of the step: part of the state, or an item.
projStep : ∀ st it {τ} → Ref (vars (st ++ˡ it)) (val τ)
         → (TupObj st ×ₒ TupObj it) ⇒ ValObj one τ
projStep []       it r         = proj r ∘ π₂
projStep (_ ∷ st) it here      = π₁ ∘ π₁
projStep (_ ∷ st) it (there r) = projStep st it r ∘ ⟨ π₂ ∘ π₁ , π₂ ⟩

-- A column read for one object: a field of the object, a value bound ahead of
-- the event columns, or an event column. `ix`, `jx` and `bx` say where the
-- event index, the object index and the bound values are.
innerLoad : ∀ {A} fs Γ vs (coll : String) (ix jx : A ⇒ IDX) (bx : A ⇒ TupObj vs)
              {τ} → Ref (inner fs (vars vs ++ˡ Γ)) (val τ) → A ⇒ ValObj one τ
innerLoad fs Γ vs coll ix jx bx {τ} r =
  innerCase fs vs r
    (λ f → loadObj τ coll f ∘ jx)
    (λ b → proj b ∘ bx)
    (λ x → loadCol one τ x ∘ ix)

-- What the items of a fold read: the event and object indices, and the bound
-- values.
ItemDom : Fields → Obj
ItemDom ws = (IDX ×ₒ IDX) ×ₒ TupObj ws

itemLoad : ∀ fs Γ ws (coll : String) {τ} → Ref (inner fs (vars ws ++ˡ Γ)) (val τ)
         → ItemDom ws ⇒ ValObj one τ
itemLoad fs Γ ws coll = innerLoad fs Γ ws coll (π₁ ∘ π₁) (π₂ ∘ π₁) π₂

lowerItems : ∀ fs Γ ws (coll : String) {it}
           → Exprs (inner fs (vars ws ++ˡ Γ)) it → ItemDom ws ⇒ TupObj it
lowerItems fs Γ ws coll = Lower.lowerTup (itemLoad fs Γ ws coll) (noColls fs)

lowerStart : ∀ {st} → Exprs [] st → 𝟙 ⇒ TupObj st
lowerStart = Lower.lowerTup (λ ()) (λ ())

lowerResult : ∀ st {τ} → Expr (vars st) τ → TupObj st ⇒ ValObj one τ
lowerResult st = Lower.lowerOne proj (noCollsV st)

lowerStep : ∀ st it → Exprs (vars (st ++ˡ it)) st → (TupObj st ×ₒ TupObj it) ⇒ TupObj st
lowerStep st it = Lower.lowerTup (projStep st it) (noCollsV (st ++ˡ it))

-- One turn of the loop: the indices, the bound values and the old state, to
-- the new state.
lowerTurn : ∀ fs Γ ws (coll : String) {it st}
          → Exprs (inner fs (vars ws ++ˡ Γ)) it → Exprs (vars (st ++ˡ it)) st
          → (ItemDom ws ×ₒ TupObj st) ⇒ TupObj st
lowerTurn fs Γ ws coll {it} {st} items step =
  lowerStep st it step ∘ ⟨ π₂ , lowerItems fs Γ ws coll items ∘ π₁ ⟩

------------------------------------------------------------------------
-- The body of an `each`
------------------------------------------------------------------------

-- The update for object `j` of event `i`, in universe `u`: the indices, the
-- mask and weight the event arrived with, and the outputs.
BodyDom : Fields → Obj
BodyDom vs = ((IDX ×ₒ IDX) ×ₒ (MaskObj one ×ₒ NumObj one)) ×ₒ TupObj vs

-- A column of the body.
eachLoad : ∀ fs Γ vs (coll : String) {τ} → Ref (inner fs (vars vs ++ˡ Γ)) (val τ)
         → BodyDom vs ⇒ ValObj one τ
eachLoad fs Γ vs coll =
  innerLoad fs Γ vs coll (π₁ ∘ π₁ ∘ π₁) (π₂ ∘ π₁ ∘ π₁) π₂

-- The scope of the body: a term reads its columns from `A`, and there are no
-- collections.
record BodySc (Γ : Schema) (A : Obj) : Set where
  field
    load : ∀ {τ} → Ref Γ (val τ) → A ⇒ ValObj one τ
    flat : ∀ {gs} → Ref Γ (objs gs) → ⊥

open BodySc

private
  variable
    A : Obj

-- Read the bound values ahead of the columns already there.
boundLoad : ∀ {Γ} us (get : ∀ {τ} → Ref (vars us) (val τ) → A ⇒ ValObj one τ)
          → (∀ {τ} → Ref Γ (val τ) → A ⇒ ValObj one τ)
          → ∀ {τ} → Ref (vars us ++ˡ Γ) (val τ) → A ⇒ ValObj one τ
boundLoad []       get load r         = load r
boundLoad (_ ∷ us) get load here      = get here
boundLoad (_ ∷ us) get load (there r) = boundLoad us (λ b → get (there b)) load r

private
  noBound : ∀ {Γ} us → (∀ {gs} → Ref Γ (objs gs) → ⊥)
          → ∀ {gs} → Ref (vars us ++ˡ Γ) (objs gs) → ⊥
  noBound []       flat r         = flat r
  noBound (_ ∷ us) flat (there r) = noBound us flat r

extendBody : ∀ {Γ} vs → BodySc Γ A → BodySc (vars vs ++ˡ Γ) (A ×ₒ TupObj vs)
extendBody vs σ = record
  { load = boundLoad vs (λ b → proj b ∘ π₂) (λ r → load σ r ∘ π₁)
  ; flat = noBound vs (flat σ)
  }

-- Bodies hold no loops of their own.
bodyScope : (p : Plan) (n : ℕ) (s : Scratch) → Scope one p n s
bodyScope p n s = record
  { Cols   = BodySc
  ; lower  = λ σ u e → Lower.lowerOne (load σ) (flat σ) (resolve u e)
  ; loop   = λ σ c _ _ _ → ⊥-elim (flat σ c)
  ; extend = extendBody
  }

rootBody : ∀ fs Γ vs (coll : String) → BodySc (inner fs (vars vs ++ˡ Γ)) (BodyDom vs)
rootBody fs Γ vs coll = record { load = eachLoad fs Γ vs coll ; flat = noColls fs }

lowerBody : (p : Plan) (n : ℕ) (s : Scratch) → ((s : Summary) → Site s → Universe → Bool)
          → Universe → (coll : String) → ∀ fs Γ vs
          → Program (inner fs (vars vs ++ˡ Γ)) → KernelFn p n s (BodyDom vs)
lowerBody p n s needed u coll fs Γ vs body =
  lowerIn needed (bodyScope p n s) (rootBody fs Γ vs coll)
    body (mkKCtx u (π₁ ∘ π₂ ∘ π₁) (π₂ ∘ π₂ ∘ π₁))

------------------------------------------------------------------------
-- The loops
------------------------------------------------------------------------

private
  -- Bodies hold no loops of their own.
  printBody : PrintGen ΣHEP
  printBody = printWith (λ _ _ _ _ _ _ _ _ _ _ _ _ → [])
                        (λ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ → [])

  open Emit printBody using (printBlockWith)

  typeStr : BTy → String
  typeStr num  = "f64"
  typeStr bool = "i1"

  types : Fields → List String
  types []             = []
  types ((_ , τ) ∷ fs) = typeStr τ ∷ types fs

  -- Names for the components of a state, numbered from `n`.
  stateNames : String → (fs : Fields) → ℕ → Names (TupObj fs)
  stateNames p []       n = ⟨⟩
  stateNames p (_ ∷ fs) n = (‵ (p ++ show n)) , stateNames p fs (suc n)

  commas : List String → String
  commas = intersperse ", "

  zipWith₃ : (String → String → String → String)
           → List String → List String → List String → List String
  zipWith₃ f (a ∷ as) (b ∷ bs) (c ∷ cs) = f a b c ∷ zipWith₃ f as bs cs
  zipWith₃ f _        _        _        = []

  -- The `scf.for`, its results called `outs`. A fold with no state has none.
  loopHead : (j lo hi unit : String) → List String → List String → List String
           → List String → String
  loopHead j lo hi unit outs accs inits [] =
    "scf.for " ++ j ++ " = " ++ lo ++ " to " ++ hi ++ " step " ++ unit ++ " {"
  loopHead j lo hi unit outs accs inits tys@(_ ∷ _) =
    commas outs ++ " = scf.for " ++ j ++ " = " ++ lo ++ " to " ++ hi ++ " step " ++ unit
      ++ " iter_args(" ++ commas (zipWith (λ a b → a ++ " = " ++ b) accs inits)
      ++ ") -> (" ++ commas tys ++ ") {"

  loopYield : List String → List String → List String
  loopYield next []          = []
  loopYield next tys@(_ ∷ _) = ("  scf.yield " ++ commas next ++ " : " ++ commas tys) ∷ []

  -- The bounds of the objects of the event at `i`, as `r_lo` and `r_hi`.
  bounds : (coll r i : String) → List String
  bounds coll r i =
      (r ++ "_one = arith.constant 1 : index")
    ∷ (r ++ "_i1 = arith.addi " ++ i ++ ", " ++ r ++ "_one : index")
    ∷ (r ++ "_o0 = memref.load %off_" ++ coll ++ "[" ++ i ++ "] : memref<?xi64>")
    ∷ (r ++ "_o1 = memref.load %off_" ++ coll ++ "[" ++ r ++ "_i1] : memref<?xi64>")
    ∷ (r ++ "_lo = arith.index_cast " ++ r ++ "_o0 : i64 to index")
    ∷ (r ++ "_hi = arith.index_cast " ++ r ++ "_o1 : i64 to index")
    ∷ []

  namesFrom : (fs : Fields) → List String → Names (TupObj fs)
  namesFrom []       _        = ⟨⟩
  namesFrom (_ ∷ fs) []       = (‵ "") , namesFrom fs []
  namesFrom (_ ∷ fs) (x ∷ xs) = (‵ x) , namesFrom fs xs

  -- Lane `k` of each vector of event values, named `r_ev0`, `r_ev1`, ….
  extractAll : (r k : String) (B : ℕ) → Fields → List String → ℕ → List String
  extractAll r k B ((_ , τ) ∷ fs) (x ∷ xs) j =
    (r ++ "_ev" ++ show j ++ " = vector.extract " ++ x ++ "[" ++ k ++ "] : " ++ typeStr τ
       ++ " from " ++ vecStr τ)
    ∷ extractAll r k B fs xs (suc j)
    where
      vecStr : BTy → String
      vecStr num  = numStr (batch B)
      vecStr bool = maskStr (batch B)
  extractAll r k B _ _ _ = []

  extracted : (r : String) → List String → ℕ → List String
  extracted r []       j = []
  extracted r (_ ∷ xs) j = (r ++ "_ev" ++ show j) ∷ extracted r xs (suc j)

  -- `r` = `result` of the fold over the objects of the event at `i`. The loop's
  -- results are read by the result's block; `r` then copies its value.
  laneLoop : String → (fs : Fields) (Γ : Schema) (ws : Fields) {it st : Fields} {τ : BTy}
           → Exprs (inner fs (vars ws ++ˡ Γ)) it → Exprs [] st
           → Exprs (vars (st ++ˡ it)) st → Expr (vars st) τ
           → List String → (r i : String) → List String
  laneLoop coll fs Γ ws {st = st} {τ = τ} items start step result bound r i
    with printBlockWith (r ++ "_z") (cseC (emit (lowerStart start))) (ext ε ⟨⟩) 0
       | printBlockWith (r ++ "_e") (cseC (emit (lowerTurn fs Γ ws coll items step)))
                        (ext ε (((‵ i , ‵ (r ++ "_j")) , namesFrom ws bound)
                                , stateNames (r ++ "_acc") st 0)) 0
       | printBlockWith (r ++ "_d") (cseC (emit (lowerResult st result)))
                        (ext ε (stateNames (r ++ "_s") st 0)) 0
  ... | startLines , z | lines , next | resultLines , ‵ x =
      startLines
      ++ˡ bounds coll r i
      ++ˡ loopHead (r ++ "_j") (r ++ "_lo") (r ++ "_hi") (r ++ "_one")
        (names (stateNames (r ++ "_s") st 0)) (names (stateNames (r ++ "_acc") st 0))
        (names z) (types st)
    ∷ mapˡ (λ l → "  " ++ l) lines
      ++ˡ loopYield (names next) (types st)
      ++ˡ "}"
        ∷ resultLines
      ++ˡ (r ++ "_t = arith.constant true")
        ∷ (r ++ " = arith.select " ++ r ++ "_t, " ++ x ++ ", " ++ x ++ " : " ++ typeStr τ)
        ∷ []

  -- A batch runs one loop per lane: events own different numbers of objects.
  -- Each lane takes its own bound values out of the vectors.
  loopLines : LoopPrinter
  loopLines one       coll fs Γ ws items start step result bound r i =
    laneLoop coll fs Γ ws items start step result bound r i
  loopLines (batch B) coll fs Γ ws {τ = τ} items start step result bound r i =
      (r ++ "_B = arith.constant " ++ show B ++ " : index")
    ∷ (r ++ "_base = arith.muli " ++ i ++ ", " ++ r ++ "_B : index")
    ∷ (r ++ "_a0 = arith.constant dense<" ++ zeroStr τ ++ "> : " ++ vecStr τ)
    ∷ foldr (λ l rest → lane l ++ˡ rest) [] (upTo B)
    where
      zeroStr : BTy → String
      zeroStr num  = "0.0"
      zeroStr bool = "false"

      vecStr : BTy → String
      vecStr num  = numStr (batch B)
      vecStr bool = maskStr (batch B)

      lane : ℕ → List String
      lane l =
        let n = show l
            to = if suc l ≡ᵇ B then r else r ++ "_a" ++ show (suc l)
        in (r ++ "_l" ++ n ++ " = arith.constant " ++ n ++ " : index")
           ∷ (r ++ "_i" ++ n ++ "x = arith.addi " ++ r ++ "_base, " ++ r ++ "_l" ++ n ++ " : index")
           ∷ extractAll (r ++ "_v" ++ n) n B ws bound 0
           ++ˡ laneLoop coll fs Γ ws items start step result (extracted (r ++ "_v" ++ n) bound 0)
                 (r ++ "_v" ++ n) (r ++ "_i" ++ n ++ "x")
           ++ˡ (to ++ " = vector.insert " ++ r ++ "_v" ++ n ++ ", " ++ r ++ "_a" ++ n
                  ++ " [" ++ n ++ "] : " ++ typeStr τ ++ " into " ++ vecStr τ)
             ∷ []

private
  -- The scratch, by the names of its tensors, and their types.
  scratchNames : ∀ p s → List String → Names (ScratchObj p s)
  scratchNames p none           _            = ⟨⟩
  scratchNames p (perEvent _ _) (y ∷ st ∷ _) = ‵ y , ‵ st
  scratchNames p (perEvent _ _) _            = ‵ "" , ‵ ""

  scratchTypes : Plan → Scratch → List String
  scratchTypes p none           = []
  scratchTypes p (perEvent L _) =
      totalStr L (nVarSlots p) (nHistSlots p) (nBinSlots p)
    ∷ stampStr L (nVarSlots p) (nHistSlots p) (nBinSlots p) ∷ []

  -- One name for each tensor of the scratch.
  scratchLike : Scratch → String → List String
  scratchLike none           r = []
  scratchLike (perEvent _ _) r = (r ++ "_ya") ∷ (r ++ "_sa") ∷ []

  -- One `scf.for` over the objects of the event at `i`, threading the outputs
  -- from `h`, `cf` to `hr`, `cr` and the scratch from `scr` to `scr′`. `t` and
  -- `ln` are its stamp and lane. `vals` names the body's event values.
  eachLane : (p : Plan) (n : ℕ) (s : Scratch) → ((s : Summary) → Site s → Universe → Bool)
           → Universe → (coll : String) → ∀ fs Γ vs
           → Program (inner fs (vars vs ++ˡ Γ))
           → (r h cf : String) → List String → (i t ln mask wgt : String) → List String
           → (hr cr : String) → List String → List String
  eachLane p n s needed u coll fs Γ vs body r h cf scr i t ln mask wgt vals hr cr scr′
    with printBlockWith (r ++ "_b") (cseC (emit (lowerBody p n s needed u coll fs Γ vs body)))
           (ext ε (((((‵ i , ‵ (r ++ "_j")) , (‵ mask , ‵ wgt)) , namesFrom vs vals)
                    , (‵ t , ‵ ln))
                   , ((‵ (r ++ "_ha") , ‵ (r ++ "_ca")) , scratchNames p s (scratchLike s r)))) 0
  ... | lines , ((‵ h′ , ‵ c′) , next) =
      let hty = histShapeStr (nVarSlots p) (nHistSlots p) (nBinSlots p)
          cty = cutShapeStr (nVarSlots p) n
          also : List String → String
          also = foldr (λ x rest → ", " ++ x ++ rest) ""
      in bounds coll r i
      ++ˡ (hr ++ ", " ++ cr ++ also scr′ ++ " = scf.for " ++ r ++ "_j = " ++ r ++ "_lo to " ++ r ++ "_hi step "
             ++ r ++ "_one iter_args(" ++ r ++ "_ha = " ++ h ++ ", " ++ r ++ "_ca = " ++ cf
             ++ also (zipWith (λ a b → a ++ " = " ++ b) (scratchLike s r) scr)
             ++ ") -> (" ++ hty ++ ", " ++ cty ++ also (scratchTypes p s) ++ ") {")
        ∷ mapˡ (λ l → "  " ++ l) lines
      ++ˡ ("  scf.yield " ++ h′ ++ ", " ++ c′ ++ also (names next)
             ++ " : " ++ hty ++ ", " ++ cty ++ also (scratchTypes p s))
        ∷ "}"
        ∷ []

  -- A batch runs one loop per lane, one after another.
  eachLines : EachPrinter
  eachLines one p n s needed u coll fs Γ vs body h cf scr i t ln mask wgt vals hr cr scr′ =
    eachLane p n s needed u coll fs Γ vs body hr h cf scr i t ln mask wgt vals hr cr scr′
  eachLines (batch B) p n s needed u coll fs Γ vs body h cf scr i t _ mask wgt vals hr cr scr′ =
      (hr ++ "_B = arith.constant " ++ show B ++ " : index")
    ∷ (hr ++ "_base = arith.muli " ++ i ++ ", " ++ hr ++ "_B : index")
    ∷ go B h cf scr
    where
      go : ℕ → String → String → List String → List String
      go zero       _ _  _   = []
      go (suc todo) h cf scr =
        let l   = B ∸ suc todo
            k   = show l
            r   = hr ++ "_v" ++ k
            h′  = if todo ≡ᵇ 0 then hr else r ++ "_h"
            cf′ = if todo ≡ᵇ 0 then cr else r ++ "_c"
            out = if todo ≡ᵇ 0 then scr′ else mapˡ (_++ "o") (scratchLike s r)
        in (r ++ "_l = arith.constant " ++ k ++ " : index")
         ∷ (r ++ "_i = arith.addi " ++ hr ++ "_base, " ++ r ++ "_l : index")
         ∷ (r ++ "_m = vector.extract " ++ mask ++ "[" ++ k ++ "] : i1 from " ++ maskStr (batch B))
         ∷ (r ++ "_w = vector.extract " ++ wgt ++ "[" ++ k ++ "] : f64 from " ++ numStr (batch B))
         ∷ extractAll r k B vs vals 0
         ++ˡ eachLane p n s needed u coll fs Γ vs body r h cf scr (r ++ "_i") t (r ++ "_l")
               (r ++ "_m") (r ++ "_w") (extracted r vals 0) h′ cf′ out
         ++ˡ go todo h′ cf′ out

-- The printer of every kernel.
printHEP : PrintGen ΣHEP
printHEP = printWith loopLines eachLines
