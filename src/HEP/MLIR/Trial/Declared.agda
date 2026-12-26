{-# OPTIONS --without-K --safe #-}

-- Trial kernels for declarations of integrals and their covariances
-- (`HEP.DSL.Blocks`), with each block at a single point.
--
-- A declaration is a list of blocks. For a block of dimension `d` at point `u`:
--   * `point` (and `apart point`): keeps `Σx` (`d` floats), updated directly;
--   * `apart gaussian`: keeps `n`, `Σx`, `diag(Σ x⊗x)` (`1 + d + d` floats);
--   * `gaussian`: keeps `n`, `Σx`, `Σ x⊗x` row-major (`1 + d + d²` floats).
--
-- Accumulation follows Option A:
--   * a block whose members all have `inOne` cells (dense integrand, such as a
--     loss and its gradient) carries `x(e)` in loop state and adds `x(e)⊗x(e)`
--     at the end of the event (`carried`);
--   * any other `gaussian` / `apart gaussian` block uses `paired`: each kept
--     value pushes its non-zero coordinates `(pos_j, w · f_j(y, θ))` into the
--     block's shared `(pcells, pweights)` buffer and accumulates the pair
--     contributions on the fly.
--
-- Mixed-point blocks are refused by `checkDeclared` (cross-point blocks come
-- later). `HEP.MLIR.Compile` is untouched.
module HEP.MLIR.Trial.Declared where

open import Data.Bool.Base using (Bool; true; false; _∧_; not; if_then_else_)
open import Data.List.Base
  using (List; []; _∷_; [_]; map; foldr; concatMap; filterᵇ; deduplicateᵇ; length; upTo)
  renaming (_++_ to _++ˡ_)
open import Data.Nat.Base using (ℕ; zero; suc; _+_; _*_)
open import Data.Nat.Show using (show)
open import Data.Product.Base using (_,_; proj₁; proj₂) renaming (_×_ to _×ᵖ_)
open import Data.String.Base using (String; _++_; intersperse; unlines)
open import Relation.Binary.PropositionalEquality using (refl)
open import Relation.Nullary.Decidable.Core using (yes; no; does)

open import Syntax.Ty using (Obj; f64; index; ‵_; _,_) renaming (_×_ to _×ₒ_)
open import HEP.MLIR.Trial.Sig hiding (add)
open import Codegen.Block Op using (ext; ε)
open import Codegen.Functor Op using (emit)
open import Codegen.CSE Op eqOp using (cseC)
open import Codegen.Emit using (module Emit)

open import HEP.DSL.Types hiding (objects)
open import HEP.DSL.Expr using (litN)
open import HEP.DSL.Analysis using (Analysis; empty; _∥_; module FreeAnalyses)
open import HEP.DSL.Arrow using (valuesOf; columnsOf)
open import HEP.DSL.Blocks
open import HEP.DSL.Dependence using (sameHist)
open import HEP.DSL.Generators
open import HEP.DSL.Output using (Outputˢ; tallyᵒ; nums; Cells; inOne; Observable)
open import HEP.DSL.Point using (Point; _≟ᵖᵗ_; nominal)
open import HEP.Backend.Accumulation using (valuesAtMost)
open import HEP.Backend.Declared using (DeclarationProblem; declarationProblems)
open import HEP.Semantics.Blocks using (dim; dims)
open import HEP.Semantics.Written using (size)
open import HEP.MLIR.Sig
  using (F64; I1; IDX; TupObj; constF; constB; addF; mulF; andI; loadWeight)
open import HEP.MLIR.LowerAnalysis using (columnArgs; columnNames; columnTypes)
open import HEP.MLIR.Trial.Lower
  using (Scope; columns; _under_; moved; binding; object; range; expr; exprs; given; cellₖ
        ; Tup; nth; put; constant; numbers; zeroF; addAt; times; provided; prim; two; idx; pick; _+ᵢ_)

open FreeAnalyses using (leaf; act)
open Scope using (coll; event)

private variable
  Γ      : Schema
  I      : Obj
  inputs : Fields

------------------------------------------------------------------------
-- Modes and static checks
------------------------------------------------------------------------

data Mode : Set where
  meanOnly diag cov : Mode

modeOf : Family → Mode
modeOf point     = meanOnly
modeOf gaussian  = cov
modeOf (apart f) with modeOf f
... | meanOnly = meanOnly
... | _        = diag

data Problem : Set where
  declaration : DeclarationProblem → Problem
  mixedPoints : (blockIndex : ℕ) → Problem

showProblem : Problem → String
showProblem (declaration _) = "declaration problem"
showProblem (mixedPoints i) = "block " ++ show i ++ " mixes points"

private
  allSamePoint : Point → List (Integrals inputs) → Bool
  allSamePoint u []       = true
  allSamePoint u (q ∷ qs) = does (u ≟ᵖᵗ pt q) ∧ allSamePoint u qs

singlePoint : List (Integrals inputs) → Bool
singlePoint []       = true
singlePoint (q ∷ qs) = allSamePoint (pt q) qs

checkDeclared : Analysis Γ → Declaration Family inputs → List Problem
checkDeclared a D = map declaration (declarationProblems a D) ++ˡ mixed 0 D
  where
    mixed : ℕ → Declaration Family inputs → List Problem
    mixed i []       = []
    mixed i (b ∷ bs) =
      (if singlePoint (members b) then [] else [ mixedPoints i ]) ++ˡ mixed (suc i) bs

------------------------------------------------------------------------
-- Leaf matching and value bounds
------------------------------------------------------------------------

isOne : ∀ {ys} → Cells ys → Bool
isOne inOne = true
isOne _     = false

allOne : List (Integrals inputs) → Bool
allOne []       = true
allOne (q ∷ qs) = isOne (cells q) ∧ allOne qs

-- Count every non-tally leaf whose fields equal `zs`. Used with `valuesAtMost`
-- to bound how many records feed an `Integrals` entry.
countedFor : Fields → Analysis Γ → Analysis Γ
countedFor zs empty     = empty
countedFor zs (a ∥ b)   = countedFor zs a ∥ countedFor zs b
countedFor zs (leaf (observeᵍ _ tallyᵒ _))  = empty
countedFor zs (leaf (observeᵍ {ys′} n _ _)) =
  if does (ys′ ≟ᶠˢ zs) then leaf (histᵍ n (axis 1 0 1) (litN 0)) else empty
countedFor zs (act g a) = act g (countedFor zs a)

memberBound : Analysis Γ → Integrals inputs → ℕ
memberBound a q = length (parts q) * valuesAtMost (name q) "" (countedFor (ys q) a)

blockBound : Analysis Γ → List (Integrals inputs) → ℕ
blockBound a []       = 0
blockBound a (q ∷ qs) = memberBound a q + blockBound a qs

isTally : ∀ {ys} → Outputˢ ys → Bool
isTally tallyᵒ = true
isTally _      = false

------------------------------------------------------------------------
-- Layout
------------------------------------------------------------------------

blockOutSize : Mode → ℕ → ℕ
blockOutSize meanOnly d = d
blockOutSize diag     d = 1 + d + d
blockOutSize cov      d = 1 + d + d * d

record BlockSlot (inputs : Fields) : Set where
  field
    blockIndex  : ℕ
    mode        : Mode
    blockPt     : Point
    isCarried   : Bool
    dimension   : ℕ
    n₀ sum₀ cov₀ carry₀ pairs₀ counter₀ : ℕ
    blockMembers : List (Integrals inputs)

open BlockSlot

record Entry (inputs : Fields) : Set where
  field
    owner       : BlockSlot inputs
    spec        : Integrals inputs
    entryOffset : ℕ   -- offset of this member inside its block's `x` vector

open Entry

record Sizes : Set where
  field
    outs carries pairs counters : ℕ

open Sizes

pointsOf : Declaration Family inputs → List Point
pointsOf D = deduplicateᵇ (λ u v → does (u ≟ᵖᵗ v)) (concatMap pts D)
  where
    pts : Block Family inputs → List Point
    pts b with members b
    ... | []      = []
    ... | (q ∷ _) = [ pt q ]

module Layout {Γ} (a : Analysis Γ) (D : Declaration Family inputs) where

  private
    build : ℕ → Sizes → Declaration Family inputs → Sizes ×ᵖ (List (BlockSlot inputs) ×ᵖ List (Entry inputs))
    build i z []       = z , ([] , [])
    build i z (b ∷ bs) with build (suc i) z′ bs
      where
        m        = modeOf (family b)
        d        = dims (members b)
        sz       = blockOutSize m d
        carried? = caseMode m (allOne (members b))
          where
            caseMode : Mode → Bool → Bool
            caseMode meanOnly _ = false
            caseMode _        x = x
        paired?  = caseMode m (not (allOne (members b)))
          where
            caseMode : Mode → Bool → Bool
            caseMode meanOnly _ = false
            caseMode _        x = x
        pb       = blockBound a (members b)
        z′       = record z
          { outs     = outs z + sz
          ; carries  = carries z + (if carried? then d else 0)
          ; pairs    = pairs z + (if paired? then pb else 0)
          ; counters = counters z + (if paired? then 1 else 0) }
    ... | zEnd , (bSlots , es) =
      zEnd , (bslot ∷ bSlots , mkEntries 0 (members b) ++ˡ es)
      where
        m        = modeOf (family b)
        d        = dims (members b)
        carried? = caseMode m (allOne (members b))
          where
            caseMode : Mode → Bool → Bool
            caseMode meanOnly _ = false
            caseMode _        x = x
        u        = headPt (members b)
          where
            headPt : List (Integrals inputs) → Point
            headPt []      = nominal
            headPt (q ∷ _) = pt q

        bslot : BlockSlot inputs
        bslot = record
          { blockIndex = i ; mode = m ; blockPt = u ; isCarried = carried?
          ; dimension = d
          ; n₀ = outs z ; sum₀ = outs z + (if isMean m then 0 else 1)
          ; cov₀ = outs z + 1 + d
          ; carry₀ = carries z ; pairs₀ = pairs z ; counter₀ = counters z
          ; blockMembers = members b }
          where
            isMean : Mode → Bool
            isMean meanOnly = true
            isMean _        = false

        mkEntries : ℕ → List (Integrals inputs) → List (Entry inputs)
        mkEntries off []       = []
        mkEntries off (q ∷ qs) =
          record { owner = bslot ; spec = q ; entryOffset = off } ∷ mkEntries (off + dim q) qs

  private
    built = build 0 (record { outs = 0 ; carries = 0 ; pairs = 0 ; counters = 0 }) D

  sizes : Sizes
  sizes = proj₁ built

  blocks : List (BlockSlot inputs)
  blocks = proj₁ (proj₂ built)

  entries : List (Entry inputs)
  entries = proj₂ (proj₂ built)

------------------------------------------------------------------------
-- One point
------------------------------------------------------------------------

module AtPoint (z : Sizes) (u : Point) (liveBlocks : List (BlockSlot inputs))
               (liveEntries : List (Entry inputs)) where

  private
    N = carries z

  Buffers Locals State : Obj
  Buffers = Array (outs z) f64 ×ₒ (Array (pairs z) index ×ₒ Array (pairs z) f64)
  Locals  = Tup f64 N ×ₒ Tup index (counters z)
  State   = Locals ×ₒ Buffers

  private
    record Parts (I : Obj) : Set where
      constructor parts′
      field
        carried′ : I ⇒ Tup f64 N
        counts   : I ⇒ Tup index (counters z)
        out      : I ⇒ Array (outs z) f64
        pcells   : I ⇒ Array (pairs z) index
        pweights : I ⇒ Array (pairs z) f64

    open Parts

    split : I ⇒ State → Parts I
    split s = record
      { carried′ = π₁ ∘ π₁ ∘ s
      ; counts   = π₂ ∘ π₁ ∘ s
      ; out      = π₁ ∘ π₂ ∘ s
      ; pcells   = π₁ ∘ π₂ ∘ π₂ ∘ s
      ; pweights = π₂ ∘ π₂ ∘ π₂ ∘ s }

    join : Parts I → I ⇒ State
    join p =
      ⟨ ⟨ carried′ p , counts p ⟩
      , ⟨ out p , ⟨ pcells p , pweights p ⟩ ⟩ ⟩

  -- Append one coordinate `(pos, val)` into a `paired` block.
  pushCoord : BlockSlot inputs → I ⇒ I1 → I ⇒ IDX → I ⇒ F64 → I ⇒ State → I ⇒ State
  pushCoord {I = I} b c pos v s = go (mode b)
    where
      d  = dimension b
      p₀ = pairs₀ b
      c₀ = counter₀ b

      go : Mode → I ⇒ State
      go meanOnly = s
      go diag = provided c ⟨ pos , v ⟩ body s
        where
          LoopRead : Obj
          LoopRead = IDX ×ₒ (Array (pairs z) index ×ₒ Array (pairs z) f64)

          pairSum : ((LoopRead ×ₒ IDX) ×ₒ F64) ⇒ F64
          pairSum = two addF π₂ (pick num same wQ zeroF)
            where
              idxQ = (π₂ ∘ π₁) +ᵢ p₀
              cQ   = gen (get _ index) ∘ ⟨ π₁ ∘ π₂ ∘ π₁ ∘ π₁ , idxQ ⟩
              wQ   = gen (get _ f64)   ∘ ⟨ π₂ ∘ π₂ ∘ π₁ ∘ π₁ , idxQ ⟩
              same = gen eqI ∘ ⟨ cQ , π₁ ∘ π₁ ∘ π₁ ⟩

          body : ((IDX ×ₒ F64) ×ₒ State) ⇒ State
          body = join (record q
            { out      = addAt _ 0 (pos′ +ᵢ cov₀ b) [ vv ] (addAt _ 0 (pos′ +ᵢ sum₀ b) [ v′ ] (out q))
            ; pcells   = gen (set _ index) ∘ ⟨ pcells q , ⟨ slot , pos′ ⟩ ⟩
            ; pweights = gen (set _ f64)   ∘ ⟨ pweights q , ⟨ slot , v′ ⟩ ⟩
            ; counts   = put (counters z) c₀ (cnt′ +ᵢ 1) (counts q) })
            where
              q    = split π₂
              pos′ = π₁ ∘ π₁
              v′   = π₂ ∘ π₁
              cnt′ = nth (counters z) c₀ (idx 0) (counts q)
              slot = cnt′ +ᵢ p₀
              sQ   = gen (loop pairSum)
                       ∘ ⟨ ⟨ idx 0 , cnt′ ⟩ , ⟨ ⟨ pos′ , ⟨ pcells q , pweights q ⟩ ⟩ , zeroF ⟩ ⟩
              vv   = two mulF v′ (two addF v′ (two addF sQ sQ))

      go cov = provided c ⟨ pos , v ⟩ body s
        where
          LoopRead : Obj
          LoopRead = IDX ×ₒ (F64 ×ₒ (Array (pairs z) index ×ₒ Array (pairs z) f64))

          pairCov : ((LoopRead ×ₒ IDX) ×ₒ Array (outs z) f64) ⇒ Array (outs z) f64
          pairCov = addAt _ 0 off₂ [ vv ] (addAt _ 0 off₁ [ vv ] π₂)
            where
              p′   = π₁ ∘ π₁ ∘ π₁
              v′   = π₁ ∘ π₂ ∘ π₁ ∘ π₁
              pc   = π₁ ∘ π₂ ∘ π₂ ∘ π₁ ∘ π₁
              pw   = π₂ ∘ π₂ ∘ π₂ ∘ π₁ ∘ π₁
              idxQ = (π₂ ∘ π₁) +ᵢ p₀
              cQ   = gen (get _ index) ∘ ⟨ pc , idxQ ⟩
              wQ   = gen (get _ f64)   ∘ ⟨ pw , idxQ ⟩
              vv   = two mulF v′ wQ
              off₁ = (gen addI ∘ ⟨ times d p′ , cQ ⟩) +ᵢ cov₀ b
              off₂ = (gen addI ∘ ⟨ times d cQ , p′ ⟩) +ᵢ cov₀ b

          body : ((IDX ×ₒ F64) ×ₒ State) ⇒ State
          body = join (record q
            { out      = out₂
            ; pcells   = gen (set _ index) ∘ ⟨ pcells q , ⟨ slot , pos′ ⟩ ⟩
            ; pweights = gen (set _ f64)   ∘ ⟨ pweights q , ⟨ slot , v′ ⟩ ⟩
            ; counts   = put (counters z) c₀ (cnt′ +ᵢ 1) (counts q) })
            where
              q    = split π₂
              pos′ = π₁ ∘ π₁
              v′   = π₂ ∘ π₁
              cnt′ = nth (counters z) c₀ (idx 0) (counts q)
              slot = cnt′ +ᵢ p₀
              out₀ = addAt _ 0 (pos′ +ᵢ sum₀ b) [ v′ ] (out q)
              diagIdx = (gen addI ∘ ⟨ times d pos′ , pos′ ⟩) +ᵢ cov₀ b
              out₁ = addAt _ 0 diagIdx [ two mulF v′ v′ ] out₀
              out₂ = gen (loop pairCov)
                       ∘ ⟨ ⟨ idx 0 , cnt′ ⟩
                         , ⟨ ⟨ pos′ , ⟨ v′ , ⟨ pcells q , pweights q ⟩ ⟩ ⟩ , out₁ ⟩ ⟩

  -- Apply one matching entry to state `s`.
  keepEntry : ∀ {ys} → Entry inputs → I ⇒ I1 → I ⇒ F64 → I ⇒ TupObj ys → I ⇒ State → I ⇒ State
  keepEntry {I = I} {ys = ys′} e c w y s with ys′ ≟ᶠˢ ys (spec e)
  ... | no _     = s
  ... | yes refl = dispatch (mode b) (isCarried b)
    where
      q  = spec e
      b  = owner e
      m₀ = entryOffset e
      K  = length (parts q)
      fv = exprs nominal (binding (ys q) y (given inputs 0)) (integrand q)
      ws = numbers (parts q) fv
      ci = cellₖ (cells q) y

      directAt : ℕ → List (I ⇒ F64) → I ⇒ Array (outs z) f64 → I ⇒ Array (outs z) f64
      directAt j []       o = o
      directAt j (f ∷ fs) o =
        directAt (suc j) fs
          (provided c ⟨ (times K ci +ᵢ (sum₀ b + m₀ + j)) , two mulF w f ⟩
            (addAt _ 0 (π₁ ∘ π₁) [ π₂ ∘ π₁ ] π₂) o)

      carryAt : ℕ → List (I ⇒ F64) → I ⇒ Tup f64 N → I ⇒ Tup f64 N
      carryAt j []       t = t
      carryAt j (f ∷ fs) t =
        carryAt (suc j) fs
          (provided c (two mulF w f)
            (put N (carry₀ b + m₀ + j) (two addF (nth N (carry₀ b + m₀ + j) zeroF π₂) π₁) π₂) t)

      pairAt : ℕ → List (I ⇒ F64) → I ⇒ State → I ⇒ State
      pairAt j []       st = st
      pairAt j (f ∷ fs) st =
        pairAt (suc j) fs
          (pushCoord b c (times K ci +ᵢ (m₀ + j)) (two mulF w f) st)

      dispatch : Mode → Bool → I ⇒ State
      dispatch meanOnly _     = let p = split s in join (record p { out = directAt 0 ws (out p) })
      dispatch _        true  = let p = split s in join (record p { carried′ = carryAt 0 ws (carried′ p) })
      dispatch _        false = pairAt 0 ws s

  matching : String → Fields → List (Entry inputs)
  matching path zs = filterᵇ (λ e → sameHist (name (spec e)) path ∧ does (ys (spec e) ≟ᶠˢ zs)) liveEntries

  keepAll : ∀ {ys} → List (Entry inputs) → I ⇒ I1 → I ⇒ F64 → I ⇒ TupObj ys → I ⇒ State → I ⇒ State
  keepAll []       c w y s = s
  keepAll (e ∷ es) c w y s = keepAll es c w y (keepEntry e c w y s)

  alive : String → Analysis Γ → Bool
  alive path empty     = false
  alive path (a ∥ b)   = if alive path a then true else alive path b
  alive path (leaf (observeᵍ {zs} l o _)) =
    if isTally o then false else not (isNil (matching (joinPath path l) zs))
    where
      isNil : ∀ {A : Set} → List A → Bool
      isNil []      = true
      isNil (_ ∷ _) = false
  alive path (act g a) = alive (belowᵍ path g) a

  walk : String → Scope Γ I → I ⇒ I1 → I ⇒ F64 → Analysis Γ → (I ×ₒ State) ⇒ State
  walk {I = I} path σ c w a = if alive path a then go a else π₂
    where
      go : Analysis _ → _
      go empty     = π₂
      go (a ∥ b)   = walk path σ c w b ∘ ⟨ π₁ , walk path σ c w a ⟩
      go (leaf (observeᵍ {zs} l o es)) with isTally o
      ... | true  = π₂
      ... | false =
        keepAll (matching (joinPath path l) zs) (c ∘ π₁ ∘ π₁) (w ∘ π₁ ∘ π₁) (π₂ ∘ π₁) π₂
          ∘ ⟨ ⟨ π₁ , exprs u σ es ∘ π₁ ⟩ , π₂ ⟩
      go (act (withinᵍ s) a) = walk (joinPath path s) σ c w a
      go (act (keepᵍ e) a)   =
        walk path (σ under π₁) π₂ (w ∘ π₁) a
          ∘ ⟨ ⟨ π₁ , two andI c (expr u σ e) ∘ π₁ ⟩ , π₂ ⟩
      go (act (weighᵍ _ e) a) =
        walk path (σ under π₁) (c ∘ π₁) π₂ a
          ∘ ⟨ ⟨ π₁ , two mulF w (expr u σ e) ∘ π₁ ⟩ , π₂ ⟩
      go (act (bindᵍ {vs} es) a) =
        walk path (binding vs π₂ (σ under π₁)) (c ∘ π₁) (w ∘ π₁) a
          ∘ ⟨ ⟨ π₁ , exprs u σ es ∘ π₁ ⟩ , π₂ ⟩
      go (act (arrᵍ f) a) =
        walk path (moved (columnsOf f) (binding _ π₂ (σ under π₁))) (c ∘ π₁) (w ∘ π₁) a
          ∘ ⟨ ⟨ π₁ , exprs u σ (valuesOf f) ∘ π₁ ⟩ , π₂ ⟩
      go (act (eachᵍ {fs} {vs} r es) a) =
        provided (c ∘ π₁)
          (⟨ range (coll σ r) (event σ) , ⟨ w , ⟨ id , exprs u σ es ⟩ ⟩ ⟩ ∘ π₁)
          (gen (loop body) ∘ ⟨ π₁ ∘ π₁ , ⟨ π₂ ∘ π₁ , π₂ ⟩ ⟩) π₂
        where
          Read : Obj
          Read = F64 ×ₒ (I ×ₒ TupObj vs)

          before : (Read ×ₒ IDX) ⇒ I
          before = π₁ ∘ π₂ ∘ π₁

          body : ((Read ×ₒ IDX) ×ₒ State) ⇒ State
          body = walk path
            (object fs (proj₁ (coll σ r)) π₂ (binding vs (π₂ ∘ π₂ ∘ π₁) (σ under before)))
            (prim (constB true) ∘ !) (π₁ ∘ π₁) a

  -- End of event for each block at this point.
  endBlock : BlockSlot inputs → State ⇒ State
  endBlock b = go (mode b) (isCarried b)
    where
      p = split id
      d = dimension b

      oneF : ∀ {J} → J ⇒ F64
      oneF = prim (constF (natD 1)) ∘ !

      bumpN : State ⇒ Array (outs z) f64
      bumpN = addAt _ 0 (idx (n₀ b)) [ oneF ] (out p)

      addSums : ℕ → State ⇒ Array (outs z) f64 → State ⇒ Array (outs z) f64
      addSums zero    acc = acc
      addSums (suc r) acc =
        addAt _ 0 (idx (sum₀ b + r)) [ nth N (carry₀ b + r) zeroF (carried′ p) ] (addSums r acc)

      addDiag : ℕ → State ⇒ Array (outs z) f64 → State ⇒ Array (outs z) f64
      addDiag zero    acc = acc
      addDiag (suc r) acc =
        let xr = nth N (carry₀ b + r) zeroF (carried′ p) in
        addAt _ 0 (idx (cov₀ b + r)) [ two mulF xr xr ] (addDiag r acc)

      addRow : ℕ → ℕ → State ⇒ Array (outs z) f64 → State ⇒ Array (outs z) f64
      addRow r zero    acc = acc
      addRow r (suc c) acc =
        let xr = nth N (carry₀ b + r) zeroF (carried′ p)
            xc = nth N (carry₀ b + c) zeroF (carried′ p) in
        addAt _ 0 (idx (cov₀ b + r * d + c)) [ two mulF xr xc ] (addRow r c acc)

      addCov : ℕ → State ⇒ Array (outs z) f64 → State ⇒ Array (outs z) f64
      addCov zero    acc = acc
      addCov (suc r) acc = addRow r d (addCov r acc)

      go : Mode → Bool → State ⇒ State
      go meanOnly _     = id
      go diag     true  = join (record p { out = addDiag d (addSums d bumpN) })
      go cov      true  = join (record p { out = addCov  d (addSums d bumpN) })
      go _        false = join (record p { out = bumpN })

  endBlocks : List (BlockSlot inputs) → State ⇒ State
  endBlocks []       = id
  endBlocks (b ∷ bs) = endBlocks bs ∘ endBlock b

  pass : Analysis Γ → (IDX ×ₒ Buffers) ⇒ Buffers
  pass a =
    π₂ ∘ endBlocks liveBlocks
      ∘ walk "" columns (prim (constB true) ∘ !) (prim loadWeight) a
      ∘ ⟨ π₁ , ⟨ ⟨ constant N zeroF , constant (counters z) (idx 0) ⟩ , π₂ ⟩ ⟩

------------------------------------------------------------------------
-- All points
------------------------------------------------------------------------

module DeclaredKernel {Γ} (a : Analysis Γ) (D : Declaration Family inputs) where

  private
    module L = Layout a D

  sizes : Sizes
  sizes = L.sizes

  blocks : List (BlockSlot inputs)
  blocks = L.blocks

  Buffers : Obj
  Buffers = AtPoint.Buffers {inputs = inputs} sizes nominal [] []

  passes : List Point → (IDX ×ₒ Buffers) ⇒ Buffers
  passes []       = π₂
  passes (u ∷ us) = passes us
    ∘ ⟨ π₁ , AtPoint.pass sizes u (filterᵇ (λ b → does (blockPt b ≟ᵖᵗ u)) blocks)
                                  (filterᵇ (λ e → does (pt (spec e) ≟ᵖᵗ u)) L.entries) a ⟩

  update : (IDX ×ₒ Buffers) ⇒ Buffers
  update = passes (pointsOf D)

------------------------------------------------------------------------
-- Printing MLIR
------------------------------------------------------------------------

private
  depth : ℕ
  depth = 32

  open Emit (printOp depth) using (printBlockWith)

  commas : List String → String
  commas = intersperse ", "

-- `@name(columns…, %weight, %begin, %end, %out, %inputs)` adds the events from
-- `%begin` up to `%end` into `%out`, laid out block by block as `Layout` says.
emitDeclared : ∀ {Γ inputs} → String → Analysis Γ → Declaration Family inputs → String
emitDeclared {Γ} name a D = text (printBlockWith "%v" (cseC (emit (update)))
    (ext ε (‵ "%i" , (‵ "%out_t" , (‵ "%pcells_t" , ‵ "%pweights_t")))) 0)
  where
    open DeclaredKernel a D

    Buffer : Set
    Buffer = String ×ᵖ ℕ ×ᵖ String

    own all : List Buffer
    own = ("pcells" , Sizes.pairs sizes , "index")
        ∷ ("pweights" , Sizes.pairs sizes , "f64") ∷ []
    all = ("out" , Sizes.outs sizes , "f64") ∷ own

    memref tensorᵗ : Buffer → String
    memref (_ , n , t)  = "memref<" ++ show n ++ "x" ++ t ++ ">"
    tensorᵗ (_ , n , t) = "tensor<" ++ show n ++ "x" ++ t ++ ">"

    enter : Buffer → String
    enter m@(b , _) =
      "  %" ++ b ++ "_t = bufferization.to_tensor %" ++ b ++ " restrict writable : "
        ++ memref m ++ " to " ++ tensorᵗ m

    leave : Buffer ×ᵖ String → String
    leave (m@(b , _) , t) =
      "  bufferization.materialize_in_destination " ++ t ++ " in restrict writable %" ++ b
        ++ " : (" ++ tensorᵗ m ++ ", " ++ memref m ++ ") -> ()"

    allocate : Buffer → List String
    allocate m@(b , n , t) =
        ("  %" ++ b ++ " = memref.alloc() : " ++ memref m)
      ∷ ("  %" ++ b ++ "_n = arith.constant " ++ show n ++ " : index")
      ∷ ("  %" ++ b ++ "_z = arith.constant " ++ nought t ++ " : " ++ t)
      ∷ ("  scf.for %j = %zero to %" ++ b ++ "_n step %one {")
      ∷ ("    memref.store %" ++ b ++ "_z, %" ++ b ++ "[%j] : " ++ memref m)
      ∷ "  }" ∷ []
      where
        nought : String → String
        nought "f64" = "0.0"
        nought _     = "0"

    text : _ → String
    text (body , (‵ o , (‵ pc , ‵ pw))) = unlines
      ( ("func.func private @" ++ name ++ "_body(" ++ columnArgs Γ
          ++ "%weight: memref<?xf64>, %inputs: memref<?xf64>, %i: index, "
          ++ commas (map (λ m → "%" ++ proj₁ m ++ ": " ++ memref m) all) ++ ") {")
      ∷ map enter all
      ++ˡ map ("  " ++_) body
      ++ˡ map leave (zipped all (o ∷ pc ∷ pw ∷ []))
      ++ˡ "  return" ∷ "}"
      ∷ ("func.func @" ++ name ++ "(" ++ columnArgs Γ
          ++ "%weight: memref<?xf64>, %begin: index, %end: index, %out: "
          ++ memref ("out" , Sizes.outs sizes , "f64")
          ++ ", %inputs: memref<?xf64>) attributes {llvm.emit_c_interface} {")
      ∷ "  %zero = arith.constant 0 : index"
      ∷ "  %one = arith.constant 1 : index"
      ∷ concatMap allocate own
      ++ˡ "  scf.for %i = %begin to %end step %one {"
      ∷ ("    func.call @" ++ name ++ "_body(" ++ columnNames Γ ++ "%weight, %inputs, %i, "
          ++ commas (map (λ m → "%" ++ proj₁ m) all) ++ ") : (" ++ columnTypes Γ
          ++ "memref<?xf64>, memref<?xf64>, index, " ++ commas (map memref all) ++ ") -> ()")
      ∷ "  }"
      ∷ map (λ m → "  memref.dealloc %" ++ proj₁ m ++ " : " ++ memref m) own
      ++ˡ "  return" ∷ "}" ∷ [])
      where
        zipped : List Buffer → List String → List (Buffer ×ᵖ String)
        zipped (m ∷ ms) (x ∷ xs) = (m , x) ∷ zipped ms xs
        zipped _        _        = []
