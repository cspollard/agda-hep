{-# OPTIONS --without-K --safe #-}

-- The parts of a `fold` as terms of the free category, and the printer of its
-- loop. They are lowered into the same signature as the rest of a kernel and
-- printed by the same block printer; only the `scf.for` around them is written
-- here.
module HEP.MLIR.Body where

open import Data.Bool.Base using (Bool)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.List.Base using (List; []; _∷_; foldr; zipWith) renaming (map to mapˡ; _++_ to _++ˡ_)
open import Data.Nat.Base using (ℕ; suc)
open import Data.Nat.Show using (show)
open import Data.Product.Base using (_,_)
open import Data.String.Base using (String; _++_; intersperse)

open import Syntax.Ty using (Ty; Obj; 𝟙; ‵_; ⟨⟩; _,_) renaming (_×_ to _×ₒ_)
open import Codegen.Emit using (PrintGen; Names; names; module Emit)

open import HEP.DSL.Types
open import HEP.DSL.Analysis
open import HEP.MLIR.Sig
open import HEP.MLIR.Update
open import HEP.DSL.Point using (Point)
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

loadCol : (τ : BTy) → String → IDX ⇒ ValObj τ
loadCol num  name = gen (loadNum name)
loadCol bool name = gen (loadMask name)

select : ∀ {A} (τ : BTy)
       → A ⇒ I1 → A ⇒ ValObj τ → A ⇒ ValObj τ → A ⇒ ValObj τ
select num  c t f = gen selectF ∘ ⟨ c , ⟨ t , f ⟩ ⟩
select bool c t f = gen selectI ∘ ⟨ c , ⟨ t , f ⟩ ⟩

------------------------------------------------------------------------
-- Expressions about one object, whatever their columns are read from
------------------------------------------------------------------------

-- `load` reads a column; there are no collections, so no folds.
module Lower {A : Obj} {Δ : Schema}
             (load : ∀ {τ} → Ref Δ (val τ) → A ⇒ ValObj τ)
             (flat : ∀ {m gs} → Ref Δ (objs m gs) → ⊥) where

  lowerOne : ∀ {τ} → Expr Δ τ → A ⇒ ValObj τ
  lowerOne (col r)         = load r
  lowerOne (lit d)         = gen (constF d) ∘ !
  lowerOne (litB b)        = gen (constB b) ∘ !
  lowerOne (add a b)       = gen addF ∘ ⟨ lowerOne a , lowerOne b ⟩
  lowerOne (mul a b)       = gen mulF ∘ ⟨ lowerOne a , lowerOne b ⟩
  lowerOne (ge a b)        = gen cmpGeF ∘ ⟨ lowerOne a , lowerOne b ⟩
  lowerOne (eqN a b)       = gen cmpEqF ∘ ⟨ lowerOne a , lowerOne b ⟩
  lowerOne (andB a b)      = gen andI ∘ ⟨ lowerOne a , lowerOne b ⟩
  lowerOne (orB a b)       = gen orI ∘ ⟨ lowerOne a , lowerOne b ⟩
  lowerOne (notB a)        = gen notI ∘ lowerOne a
  lowerOne (ite {τ} c t f) = select τ (lowerOne c) (lowerOne t) (lowerOne f)
  lowerOne (varied v s a b) = lowerOne a                 -- already resolved
  lowerOne (fold c _ _ _ _) = ⊥-elim (flat c)

  lowerTup : ∀ {fs} → Exprs Δ fs → A ⇒ TupObj fs
  lowerTup done         = !
  lowerTup (_ ≔ e ⨾ es) = ⟨ lowerOne e , lowerTup es ⟩

------------------------------------------------------------------------
-- Items, start and step
------------------------------------------------------------------------

loadObj : (τ : BTy) → String → String → IDX ⇒ ValObj τ
loadObj num  c f = gen (loadObjNum c f)
loadObj bool c f = gen (loadObjMask c f)

-- One component of a tuple.
proj : ∀ {fs τ} → Ref (vars fs) (val τ) → TupObj fs ⇒ ValObj τ
proj {[]}     ()
proj {_ ∷ _} here      = π₁
proj {_ ∷ _} (there r) = proj r ∘ π₂

-- A column of the step: part of the state, or an item.
projStep : ∀ st it {τ} → Ref (vars (st ++ˡ it)) (val τ)
         → (TupObj st ×ₒ TupObj it) ⇒ ValObj τ
projStep []       it r         = proj r ∘ π₂
projStep (_ ∷ st) it here      = π₁ ∘ π₁
projStep (_ ∷ st) it (there r) = projStep st it r ∘ ⟨ π₂ ∘ π₁ , π₂ ⟩

-- A column read for one object: a field of the object, a value bound ahead of
-- the event columns, or an event column. `ix`, `jx` and `bx` say where the
-- event index, the object index and the bound values are.
innerLoad : ∀ {A} fs Γ vs (coll : String) (ix jx : A ⇒ IDX) (bx : A ⇒ TupObj vs)
              {τ} → Ref (inner fs (vars vs ++ˡ Γ)) (val τ) → A ⇒ ValObj τ
innerLoad fs Γ vs coll ix jx bx {τ} r =
  innerCase fs vs r
    (λ f → loadObj τ coll f ∘ jx)
    (λ b → proj b ∘ bx)
    (λ x → loadCol τ x ∘ ix)

-- What the items of a fold read: the event and object indices, and the bound
-- values.
ItemDom : Fields → Obj
ItemDom ws = (IDX ×ₒ IDX) ×ₒ TupObj ws

itemLoad : ∀ fs Γ ws (coll : String) {τ} → Ref (inner fs (vars ws ++ˡ Γ)) (val τ)
         → ItemDom ws ⇒ ValObj τ
itemLoad fs Γ ws coll = innerLoad fs Γ ws coll (π₁ ∘ π₁) (π₂ ∘ π₁) π₂

lowerItems : ∀ fs Γ ws (coll : String) {it}
           → Exprs (inner fs (vars ws ++ˡ Γ)) it → ItemDom ws ⇒ TupObj it
lowerItems fs Γ ws coll = Lower.lowerTup (itemLoad fs Γ ws coll) (noColls fs)

lowerStart : ∀ {st} → Exprs [] st → 𝟙 ⇒ TupObj st
lowerStart = Lower.lowerTup (λ ()) (λ ())

lowerResult : ∀ st {τ} → Expr (vars st) τ → TupObj st ⇒ ValObj τ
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

-- The update for object `j` of event `i`, at point `u`: the indices, the
-- mask and weight the event arrived with, and the outputs.
BodyDom : Fields → Obj
BodyDom vs = ((IDX ×ₒ IDX) ×ₒ (I1 ×ₒ F64)) ×ₒ TupObj vs

-- A column of the body.
eachLoad : ∀ fs Γ vs (coll : String) {τ} → Ref (inner fs (vars vs ++ˡ Γ)) (val τ)
         → BodyDom vs ⇒ ValObj τ
eachLoad fs Γ vs coll =
  innerLoad fs Γ vs coll (π₁ ∘ π₁ ∘ π₁) (π₂ ∘ π₁ ∘ π₁) π₂

-- The scope of the body: a term reads its columns from `A`, and there are no
-- collections.
record BodySc (Γ : Schema) (A : Obj) : Set where
  field
    load : ∀ {τ} → Ref Γ (val τ) → A ⇒ ValObj τ
    flat : ∀ {m gs} → Ref Γ (objs m gs) → ⊥

open BodySc

private
  variable
    A : Obj

-- Read the bound values ahead of the columns already there.
boundLoad : ∀ {Γ} us (get : ∀ {τ} → Ref (vars us) (val τ) → A ⇒ ValObj τ)
          → (∀ {τ} → Ref Γ (val τ) → A ⇒ ValObj τ)
          → ∀ {τ} → Ref (vars us ++ˡ Γ) (val τ) → A ⇒ ValObj τ
boundLoad []       get load r         = load r
boundLoad (_ ∷ us) get load here      = get here
boundLoad (_ ∷ us) get load (there r) = boundLoad us (λ b → get (there b)) load r

private
  noBound : ∀ {Γ} us → (∀ {m gs} → Ref Γ (objs m gs) → ⊥)
          → ∀ {m gs} → Ref (vars us ++ˡ Γ) (objs m gs) → ⊥
  noBound []       flat r         = flat r
  noBound (_ ∷ us) flat (there r) = noBound us flat r

extendBody : ∀ {Γ} vs → BodySc Γ A → BodySc (vars vs ++ˡ Γ) (A ×ₒ TupObj vs)
extendBody vs σ = record
  { load = boundLoad vs (λ b → proj b ∘ π₂) (λ r → load σ r ∘ π₁)
  ; flat = noBound vs (flat σ)
  }

-- Bodies hold no loops of their own.
bodyScope : (p : Plan) (n : ℕ) (s : Scratch) → Scope p n s
bodyScope p n s = record
  { Cols   = BodySc
  ; lower  = λ σ u e → Lower.lowerOne (load σ) (flat σ) (resolve u e)
  ; loop   = λ σ c _ _ _ → ⊥-elim (flat σ c)
  ; extend = extendBody
  }

rootBody : ∀ fs Γ vs (coll : String) → BodySc (inner fs (vars vs ++ˡ Γ)) (BodyDom vs)
rootBody fs Γ vs coll = record { load = eachLoad fs Γ vs coll ; flat = noColls fs }

lowerBody : (p : Plan) (n : ℕ) (s : Scratch) → ((s : Summary) → Site s → Point → Bool)
          → Point → (coll : String) → ∀ fs Γ vs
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
                        (λ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ → [])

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

  -- The bounds of the objects of the event at `i`, the first `top` it owns, as
  -- `r_lo` and `r_hi`.
  bounds : (coll : String) (top : ℕ) (r i : String) → List String
  bounds coll top r i =
      (r ++ "_one = arith.constant 1 : index")
    ∷ (r ++ "_i1 = arith.addi " ++ i ++ ", " ++ r ++ "_one : index")
    ∷ (r ++ "_o0 = memref.load %off_" ++ coll ++ "[" ++ i ++ "] : memref<?xi64>")
    ∷ (r ++ "_o1 = memref.load %off_" ++ coll ++ "[" ++ r ++ "_i1] : memref<?xi64>")
    ∷ (r ++ "_lo = arith.index_cast " ++ r ++ "_o0 : i64 to index")
    ∷ (r ++ "_end = arith.index_cast " ++ r ++ "_o1 : i64 to index")
    ∷ (r ++ "_top = arith.constant " ++ show top ++ " : index")
    ∷ (r ++ "_max = arith.addi " ++ r ++ "_lo, " ++ r ++ "_top : index")
    ∷ (r ++ "_hi = arith.minui " ++ r ++ "_end, " ++ r ++ "_max : index")
    ∷ []

  namesFrom : (fs : Fields) → List String → Names (TupObj fs)
  namesFrom []       _        = ⟨⟩
  namesFrom (_ ∷ fs) []       = (‵ "") , namesFrom fs []
  namesFrom (_ ∷ fs) (x ∷ xs) = (‵ x) , namesFrom fs xs

  -- `r` = `result` of the fold over the objects of the event at `i`. The loop's
  -- results are read by the result's block; `r` then copies its value.
  loopLines : LoopPrinter
  loopLines coll top fs Γ ws {st = st} {τ = τ} items start step result bound r i
    with printBlockWith (r ++ "_z") (cseC (emit (lowerStart start))) (ext ε ⟨⟩) 0
       | printBlockWith (r ++ "_e") (cseC (emit (lowerTurn fs Γ ws coll items step)))
                        (ext ε (((‵ i , ‵ (r ++ "_j")) , namesFrom ws bound)
                                , stateNames (r ++ "_acc") st 0)) 0
       | printBlockWith (r ++ "_d") (cseC (emit (lowerResult st result)))
                        (ext ε (stateNames (r ++ "_s") st 0)) 0
  ... | startLines , z | lines , next | resultLines , ‵ x =
      startLines
      ++ˡ bounds coll top r i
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

private
  -- The scratch, by the names of its tensors, and their types.
  scratchNames : ∀ p s → List String → Names (ScratchObj p s)
  scratchNames p none         _            = ⟨⟩
  scratchNames p (perEvent _) (y ∷ st ∷ _) = ‵ y , ‵ st
  scratchNames p (perEvent _) _            = ‵ "" , ‵ ""

  scratchTypes : Plan → Scratch → List String
  scratchTypes p none         = []
  scratchTypes p (perEvent _) =
      totalStr (nVarSlots p) (nHistSlots p) (nBinSlots p)
    ∷ stampStr (nVarSlots p) (nHistSlots p) (nBinSlots p) ∷ []

  -- One name for each tensor of the scratch.
  scratchLike : Scratch → String → List String
  scratchLike none         r = []
  scratchLike (perEvent _) r = (r ++ "_ya") ∷ (r ++ "_sa") ∷ []

  -- One `scf.for` over the objects of the event at `i`, threading the outputs
  -- from `h`, `cf` to `hr`, `cr` and the scratch from `scr` to `scr′`. `t` is
  -- its stamp. `vals` names the body's event values. Names inside start with `hr`.
  eachLines : EachPrinter
  eachLines p n s needed u coll top fs Γ vs body h cf scr i t mask wgt vals r cr scr′
    with printBlockWith (r ++ "_b") (cseC (emit (lowerBody p n s needed u coll fs Γ vs body)))
           (ext ε (((((‵ i , ‵ (r ++ "_j")) , (‵ mask , ‵ wgt)) , namesFrom vs vals)
                    , ‵ t)
                   , ((‵ (r ++ "_ha") , ‵ (r ++ "_ca")) , scratchNames p s (scratchLike s r)))) 0
  ... | lines , ((‵ h′ , ‵ c′) , next) =
      let hty = histShapeStr (nVarSlots p) (nHistSlots p) (nBinSlots p)
          cty = cutShapeStr (nVarSlots p) n
          also : List String → String
          also = foldr (λ x rest → ", " ++ x ++ rest) ""
      in bounds coll top r i
      ++ˡ (r ++ ", " ++ cr ++ also scr′ ++ " = scf.for " ++ r ++ "_j = " ++ r ++ "_lo to " ++ r ++ "_hi step "
             ++ r ++ "_one iter_args(" ++ r ++ "_ha = " ++ h ++ ", " ++ r ++ "_ca = " ++ cf
             ++ also (zipWith (λ a b → a ++ " = " ++ b) (scratchLike s r) scr)
             ++ ") -> (" ++ hty ++ ", " ++ cty ++ also (scratchTypes p s) ++ ") {")
        ∷ mapˡ (λ l → "  " ++ l) lines
      ++ˡ ("  scf.yield " ++ h′ ++ ", " ++ c′ ++ also (names next)
             ++ " : " ++ hty ++ ", " ++ cty ++ also (scratchTypes p s))
        ∷ "}"
        ∷ []

-- The printer of every kernel.
printHEP : PrintGen ΣHEP
printHEP = printWith loopLines eachLines
