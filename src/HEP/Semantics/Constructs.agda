{-# OPTIONS --without-K --safe #-}

-- What is proved of each generator and leaf: the facts that the syntax states
-- of them (`HEP.DSL.Generators`, `HEP.Core.Elaborate`) agree with what they mean
-- (`gen`, `HEP.Semantics.Generators`; `payloadˡ`, `HEP.Semantics.Output`). The
-- proofs about analyses use a generator or a leaf only through these.
--
-- For a generator:
--   * `gen-path`: every row is in the channels `pathᵍ`;
--   * `gen-unused`: a variation it does not use (`usesᵍ`) changes nothing;
--   * `gen-kind`: it gives as many rows as `kindᵍ` says;
--   * `gen-rename`: a renamed generator gives the same rows, up to the renaming;
--   * `gen-rescale`: rescaling slot `k` multiplies a row's weight by `c` once or
--     not at all, and only if the slot is one of `slotsᵍ`;
--   * `elaborate-gen`: its lowering to the core runs what comes after once for
--     each row.
--
-- For a leaf: `payload-hists`, `payload-rows` (the names it declares are those it
-- records), `payload-unused`, `payload-blind`, `payload-rename`,
-- `elaborate-leaf`.
module HEP.Semantics.Constructs where

open import Data.Bool.Base using (Bool; true; false; _∧_; _∨_; if_then_else_)
open import Data.Empty using (⊥-elim)
open import Data.List.Base using () renaming (_++_ to _++ˡ_)
open import Data.List.Base
  using (List; []; _∷_; [_]; _++_; map; concatMap; length; foldl; fromMaybe)
import Data.List.Properties as LP
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Binary.Pointwise using (Pointwise; []; _∷_)
import Data.List.Relation.Binary.Pointwise as PW
open import Data.List.Relation.Unary.All as All using (All; []; _∷_)
import Data.List.Relation.Unary.All.Properties as AllP
open import Data.Nat.Base using (ℕ; suc; _≤_; z≤n; s≤s)
import Data.Nat.Properties as ℕP
open import Data.List.Relation.Unary.Any using (here)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂; Σ)
open import Data.Rational.Base using (ℚ; 0ℚ; 1ℚ; _*_)
import Data.Rational.Properties as ℚP
open import Data.String.Base using (String)
import Data.String.Properties as StrP
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Unit.Base using (⊤; tt)
open import Relation.Binary.PropositionalEquality
  using (_≡_; refl; sym; trans; cong; cong₂; subst)
open import Relation.Nullary.Decidable.Core using (does; proof)
open import Relation.Nullary.Reflects using (Reflects; invert)

open import HEP.Core.Reducer
open import HEP.Core.Program
open import HEP.Core.Elaborate
open import HEP.DSL.Types
open import HEP.DSL.Analysis using (Expr; Exprs; mul; lit)
open import HEP.DSL.Arrow using (_⇒_; valuesOf; columnsOf)
open import HEP.DSL.Generators
open import HEP.DSL.Renaming
open import HEP.DSL.Point using (Point; nominal; Agree)
open import HEP.Semantics.Expr
open import HEP.Semantics.Unused
open import HEP.Semantics.Reads
open import HEP.Semantics.Arrow using (arrow-rename; run-along)
open import HEP.Semantics.Weighted using (Weighted; W)
open import HEP.Semantics.Generators using (gen)
open import HEP.Semantics.Output

private variable
  Γ Δ Θ : Schema

------------------------------------------------------------------------
-- Channels
------------------------------------------------------------------------

gen-path : ∀ u (g : Gen Γ Δ) r → All (λ y → proj₁ (proj₁ y) ≡ pathᵍ g) (gen u g r)
gen-path u (withinᵍ s)  r = refl ∷ []
gen-path u (keepᵍ c)    r with evalExpr u r c
... | true  = refl ∷ []
... | false = []
gen-path u (weighᵍ _ w) r = refl ∷ []
gen-path u (arrᵍ f)     r = refl ∷ []
gen-path u (eachᵍ c es) r = AllP.map⁺ (All.universal (λ _ → refl) (objects r c))
gen-path u (bindᵍ es)   r = refl ∷ []

------------------------------------------------------------------------
-- Variations
------------------------------------------------------------------------

gen-unused : ∀ π (g : Gen Γ Δ) r → usesᵍ π g ≡ false
           → gen π g r ≡ gen nominal g r
gen-unused π (withinᵍ s)  r q = refl
gen-unused π (keepᵍ c)    r q =
  cong (λ b → if b then [ ([] , 1ℚ) , r ] else []) (evalExpr-unused π r c q)
gen-unused π (weighᵍ _ w) r q = cong (λ x → [ ([] , x) , r ]) (evalExpr-unused π r w q)
gen-unused π (arrᵍ f)     r q = cong (λ x → [ ([] , 1ℚ) , x ]) (arr-unused π r f q)
gen-unused π (eachᵍ {fs} c es) r q =
  cong (λ x → map (λ o → ([] , 1ℚ) , innerRow {fs} o (bindRow x r)) (objects r c))
       (evalExprs-unused π r es q)
gen-unused π (bindᵍ es)   r q =
  cong (λ x → [ ([] , 1ℚ) , bindRow x r ]) (evalExprs-unused π r es q)

-- Points that agree on every parameter it mentions give the same rows.
gen-agree : ∀ π π′ (g : Gen Γ Δ) r → Agree π π′ (varsᵍ g) → gen π g r ≡ gen π′ g r
gen-agree π π′ (withinᵍ s)  r q = refl
gen-agree π π′ (keepᵍ c)    r q =
  cong (λ b → if b then [ ([] , 1ℚ) , r ] else []) (evalExpr-agree π π′ r c q)
gen-agree π π′ (weighᵍ _ w) r q = cong (λ x → [ ([] , x) , r ]) (evalExpr-agree π π′ r w q)
gen-agree π π′ (arrᵍ f)     r q = cong (λ x → [ ([] , 1ℚ) , x ]) (arr-agree π π′ r f q)
gen-agree π π′ (eachᵍ {fs} c es) r q =
  cong (λ x → map (λ o → ([] , 1ℚ) , innerRow {fs} o (bindRow x r)) (objects r c))
       (evalExprs-agree π π′ r es q)
gen-agree π π′ (bindᵍ es)   r q =
  cong (λ x → [ ([] , 1ℚ) , bindRow x r ]) (evalExprs-agree π π′ r es q)

------------------------------------------------------------------------
-- How many rows
------------------------------------------------------------------------

-- Do all the cuts hold?
holds : Point → Row Γ → List (Expr Γ bool) → Bool
holds u r []       = true
holds u r (c ∷ cs) = evalExpr u r c ∧ holds u r cs

GivesKind : Point → Row Γ → Kind Γ Δ → List (W × Row Δ) → Set
GivesKind u r (filters cs) m = (m ≡ []) ⊎ (holds u r cs ≡ true × Σ W (λ w → m ≡ [ w , r ]))
GivesKind u r maps         m = length m ≤ 1
GivesKind u r (repeats n)  m = length m ≤ n

gen-kind : ∀ u (g : Gen Γ Δ) r → GivesKind u r (kindᵍ g) (gen u g r)
gen-kind u (withinᵍ s)  r = inj₂ (refl , _ , refl)
gen-kind u (keepᵍ c)    r with evalExpr u r c
... | true  = inj₂ (refl , _ , refl)
... | false = inj₁ refl
gen-kind u (weighᵍ _ w) r = inj₂ (refl , _ , refl)
gen-kind u (arrᵍ f)     r = s≤s z≤n
gen-kind u (eachᵍ {m = m} c es) r =
  subst (_≤ m) (sym (LP.length-map _ (objects r c))) (objects-≤ r c)
gen-kind u (bindᵍ es)   r = s≤s z≤n

------------------------------------------------------------------------
-- Renaming
------------------------------------------------------------------------

-- The same channel and weight, and a row that reads the other through `ρ`.
Renames : Ren Γ Δ → W × Row Γ → W × Row Δ → Set
Renames ρ (w , x) (w′ , x′) = w ≡ w′ × Reads ρ x x′

private
  id-reads : ∀ {x x′ : Row Γ} → x ≡ x′ → Reads idʳ x x′
  id-reads {x = x} refl y = trans (cong (lookupSource x) (ren-id y)) (lookup-itself x y)

gen-rename : ∀ u (ρ : Ren Γ Δ) r r′ → Reads ρ r r′ → (g : Gen Δ Θ)
           → Pointwise (Renames (underᵍ (renameᵍ ρ g)))
                       (gen u (genʳ (renameᵍ ρ g)) r) (gen u g r′)
gen-rename u ρ r r′ q (withinᵍ s)  = (refl , q) ∷ []
gen-rename u ρ r r′ q (keepᵍ c)
  rewrite rename-eval u ρ r r′ q c with evalExpr u r′ c
... | true  = (refl , q) ∷ []
... | false = []
gen-rename u ρ r r′ q (weighᵍ _ w) =
  (cong ([] ,_) (rename-eval u ρ r r′ q w) , q) ∷ []
gen-rename u ρ r r′ q (arrᵍ f)     = (refl , id-reads (arrow-rename ρ r r′ q f u)) ∷ []
gen-rename u ρ r r′ q (eachᵍ {fs} {vs} c es)
  rewrite renames-eval u ρ r r′ q es | reads-objects ρ r r′ q c =
  over (objects r′ c)
  where
    ρ′ = innerʳ fs (underʳ vs ρ)

    reads : ∀ o → Reads ρ′ (innerRow {fs} o (bindRow (evalExprs u r′ es) r))
                          (innerRow {fs} o (bindRow (evalExprs u r′ es) r′))
    reads o = inner-reads fs (underʳ vs ρ) _ _
                (under-reads vs ρ r r′ q (evalExprs u r′ es)) o

    over : ∀ os → Pointwise (Renames ρ′)
                    (map (λ o → ([] , 1ℚ) , innerRow {fs} o (bindRow (evalExprs u r′ es) r)) os)
                    (map (λ o → ([] , 1ℚ) , innerRow {fs} o (bindRow (evalExprs u r′ es) r′)) os)
    over []       = []
    over (o ∷ os) = (refl , reads o) ∷ over os
gen-rename u ρ r r′ q (bindᵍ {vs} es)
  rewrite renames-eval u ρ r r′ q es =
  (refl , under-reads vs ρ r r′ q (evalExprs u r′ es)) ∷ []

------------------------------------------------------------------------
-- Scale factors
------------------------------------------------------------------------

-- The same channel and row, and the same weight or, in a slot of `ks`, `c`
-- times it.
Rescales : String → List String → ℚ → W × Row Γ → W × Row Γ → Set
Rescales k ks c ((p , v) , x) ((p′ , v′) , x′) =
  p ≡ p′ × x ≡ x′ × (v ≡ v′ ⊎ (v ≡ v′ * c × k ∈ ks))

private
  unscaled : ∀ {k ks c} (m : List (W × Row Γ)) → Pointwise (Rescales k ks c) m m
  unscaled m = PW.refl (refl , refl , inj₁ refl)

gen-rescale : ∀ u k c (g : Gen Γ Δ) r
            → Pointwise (Rescales k (slotsᵍ g) (toℚ c))
                        (gen u (rescaleᵍ k c g) r) (gen u g r)
gen-rescale u k c (withinᵍ s)  r = unscaled _
gen-rescale u k c (keepᵍ e)    r = unscaled _
gen-rescale u k c (weighᵍ j w) r with does (j StrP.≟ k) in eq
... | false = unscaled _
... | true  = (refl , refl , inj₂ (refl , here (sym j≡k))) ∷ []
  where j≡k = invert (subst (Reflects (j ≡ k)) eq (proof (j StrP.≟ k)))
gen-rescale u k c (arrᵍ f)     r = unscaled _
gen-rescale u k c (eachᵍ e es) r = unscaled _
gen-rescale u k c (bindᵍ es)   r = unscaled _

------------------------------------------------------------------------
-- The core
------------------------------------------------------------------------

private
  one-row : ∀ u (x : Row Γ) w (p : Program Γ)
          → run u x w p ≡ run u x (w * 1ℚ) p ++ []
  one-row u x w p =
    sym (trans (LP.++-identityʳ _) (cong (λ v → run u x v p) (ℚP.*-identityʳ w)))

elaborate-gen : ∀ (g : Gen Γ Δ) (k : Program Δ) → ∀ u r w
              → run u r w (elaborateᵍ g k)
                ≡ concatMap (λ ((_ , v) , x) → run u x (w * v) k) (gen u g r)
elaborate-gen (withinᵍ s)  k u r w = one-row u r w k
elaborate-gen (keepᵍ c)    k u r w with evalExpr u r c
... | true  = one-row u r w k
... | false = refl
elaborate-gen (weighᵍ _ v) k u r w = sym (LP.++-identityʳ _)
elaborate-gen (arrᵍ f)     k u r w =
  trans (run-along f k u r w) (one-row u (⟦ f ⟧⇒ u r) w k)
elaborate-gen (eachᵍ {fs} c es) k u r w =
  sym (trans (LP.concatMap-map _ _ (objects r c))
             (LP.concatMap-cong
                (λ o → cong (λ v → run u (innerRow {fs} o (bindRow (evalExprs u r es) r)) v k)
                            (ℚP.*-identityʳ w))
                (objects r c)))
elaborate-gen (bindᵍ es)   k u r w = one-row u (bindRow (evalExprs u r es) r) w k

------------------------------------------------------------------------
-- Leaves
------------------------------------------------------------------------

fillNames tickNames : List Payload → List String
fillNames []               = []
fillNames (fillᵖ n _ _ ∷ m) = n ∷ fillNames m
fillNames (tickᵖ _ _ ∷ m)  = fillNames m
fillNames (notedᵖ _ _ _ ∷ m) = fillNames m
tickNames []               = []
tickNames (fillᵖ _ _ _ ∷ m) = tickNames m
tickNames (tickᵖ n _ ∷ m)  = n ∷ tickNames m
tickNames (notedᵖ _ _ _ ∷ m) = tickNames m

payload-hists : ∀ u (l : Leaf Γ) r → fillNames (payloadˡ u l r) ≡ fromMaybe (histNameˡ l)
payload-hists u (histᵍ n x e) r = refl
payload-hists u (tallyᵍ n c)  r = refl
payload-hists u (foldᵍ n W es) r = refl

payload-rows : ∀ u (l : Leaf Γ) r → tickNames (payloadˡ u l r) ≡ rowNamesˡ l
payload-rows u (histᵍ n x e) r = refl
payload-rows u (tallyᵍ n c)  r = refl
payload-rows u (foldᵍ n W es) r = refl

payload-unused : ∀ π (l : Leaf Γ) r → selectsˡ π l ≡ false → observesˡ π l ≡ false
               → payloadˡ π l r ≡ payloadˡ nominal l r
payload-unused π (histᵍ n x e) r _ q = cong (λ y → [ fillᵖ n x y ]) (evalExpr-unused π r e q)
payload-unused π (tallyᵍ n c)  r q _ = cong (λ b → [ tickᵖ n b ]) (evalExpr-unused π r c q)
payload-unused π (foldᵍ n W es) r q _ = cong (λ y → [ notedᵖ n W y ]) (evalExprs-unused π r es q)

payload-agree : ∀ π π′ (l : Leaf Γ) r → Agree π π′ (varsˡ l)
              → payloadˡ π l r ≡ payloadˡ π′ l r
payload-agree π π′ (observeᵍ n o es) r q =
  cong (λ y → [ keptᵖ n o y ]) (evalExprs-agree π π′ r es q)

-- A payload without the value it observed.
unobserved : Payload → Payload
unobserved (fillᵖ n x _)  = fillᵖ n x 0ℚ
unobserved (tickᵖ n q)    = tickᵖ n q
unobserved (notedᵖ n W y) = notedᵖ n W y

payload-blind : ∀ π (l : Leaf Γ) r → selectsˡ π l ≡ false
              → map unobserved (payloadˡ π l r)
                ≡ map unobserved (payloadˡ nominal l r)
payload-blind π (histᵍ n x e) r _ = refl
payload-blind π (tallyᵍ n c)  r q = cong (λ b → [ tickᵖ n b ]) (evalExpr-unused π r c q)
payload-blind π (foldᵍ n W es) r q =
  cong (λ y → [ notedᵖ n W y ]) (evalExprs-unused π r es q)

payload-rename : ∀ u (ρ : Ren Γ Δ) r r′ → Reads ρ r r′ → (l : Leaf Δ)
               → payloadˡ u (renameˡ ρ l) r ≡ payloadˡ u l r′
payload-rename u ρ r r′ q (observeᵍ n o es) =
  cong (λ y → [ keptᵖ n o y ]) (renames-eval u ρ r r′ q es)

-- What the core emits for the payload of a leaf at channel path `p`, its rows
-- from number `n`.
emit : String → ℚ → ℕ → List Payload → List Emission
emit p w n []                = []
emit p w n (fillᵖ h x v ∷ m) =
  emission moments (joinPath p h , x) (binOf x v) (Reducer.act momentsR w (entry moments v))
    ∷ emit p w n m
emit p w n (tickᵖ _ q ∷ m)   =
  emission counts n 0 (Reducer.act countsR w (entry counts q)) ∷ emit p w (suc n) m
-- The core has no accumulation for a written output (`HEP.Backend.Check`
-- reports `notLowered`, so `compile` refuses it).
emit p w n (notedᵖ _ _ _ ∷ m) = emit p w n m

elaborate-leaf : ∀ p n (l : Leaf Γ) u r w
               → run u r w (elaborateˡ p n l) ≡ emit p w n (payloadˡ u l r)
elaborate-leaf p n (histᵍ h x e) u r w = refl
elaborate-leaf p n (tallyᵍ h c)  u r w = refl
elaborate-leaf p n (foldᵍ h W es) u r w = refl
