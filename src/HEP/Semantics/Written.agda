{-# OPTIONS --without-K --safe #-}

-- The meaning of a written output (`HEP.DSL.Output`): the output `(N , φ)` of
-- `HEP.Semantics.Run` with
--
--     N = cells → ℚᵐ,     φ bag c = end (Σ_{(w , y) ∈ bag, cell y = c} each (w , y)).
--
-- `output` is the one function that gives every syntax of an output its meaning,
-- the named ones too. `φ` of the empty bag is zero (`output-skips`), since `end`
-- sends 0 to 0 (`end-zero`).
--
-- The output's own expressions name no variation, and are read at nominal.
module HEP.Semantics.Written where

open import Algebra.Bundles using (CommutativeMonoid)
import Algebra.Construct.Pointwise as Pointwise
open import Data.Bool.Base using (Bool; true; false; _∧_; _∨_; T; if_then_else_)
open import Data.Bool.Properties using (T-≡)
open import Data.List.Base using (List; []; _∷_; _++_; map; foldr; length; null)
open import Data.List.Relation.Binary.Permutation.Propositional using (_↭_)
open import Data.List.Relation.Binary.Permutation.Propositional.Properties using (map⁺)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _≡ᵇ_; _<ᵇ_)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Data.Rational.Base using (ℚ; 0ℚ; _+_; _*_)
import Data.Rational.Properties as ℚP
open import Data.String.Base using (String)
open import Data.Vec.Base using (Vec; []; _∷_; replicate; zipWith)
import Data.Vec.Properties as VecP
open import Function.Bundles using (Equivalence)
open import Level using (0ℓ)
open import Relation.Binary.PropositionalEquality
  using (_≡_; refl; sym; trans; cong; cong₂; isEquivalence)
open import Relation.Nullary.Decidable.Core using (yes; no)

open import HEP.DSL.Types
open import HEP.DSL.Expr
open import HEP.DSL.Output
open import HEP.DSL.Uses using (exprsVars)
open import HEP.DSL.Point using (nominal; active)
open import HEP.Semantics.Expr using (evalExpr; evalExprs)
open import HEP.Semantics.Output using (binOf)
open import HEP.Semantics.Run

------------------------------------------------------------------------
-- Vectors of numbers, added
------------------------------------------------------------------------

vecs : ℕ → CommutativeMonoid 0ℓ 0ℓ
vecs n = record
  { Carrier = Vec ℚ n ; _≈_ = _≡_ ; _∙_ = zipWith _+_ ; ε = replicate n 0ℚ
  ; isCommutativeMonoid = record
    { isMonoid = record
      { isSemigroup = record
        { isMagma = record { isEquivalence = isEquivalence ; ∙-cong = cong₂ (zipWith _+_) }
        ; assoc   = VecP.zipWith-assoc ℚP.+-assoc }
      ; identity = VecP.zipWith-identityˡ ℚP.+-identityˡ , VecP.zipWith-identityʳ ℚP.+-identityʳ }
    ; comm = VecP.zipWith-comm ℚP.+-comm } }

-- A row of named numbers as a vector, and back.
toVec : ∀ ns → ORow (nums ns) → Vec ℚ (length ns)
toVec []       []      = []
toVec (_ ∷ ns) (x ∷ o) = x ∷ toVec ns o

fromVec : ∀ ns → Vec ℚ (length ns) → ORow (nums ns)
fromVec []       []      = []
fromVec (_ ∷ ns) (x ∷ v) = x ∷ fromVec ns v

------------------------------------------------------------------------
-- Cells
------------------------------------------------------------------------

private
  variable
    ys : Fields

size : Cells ys → ℕ
size inOne        = 1
size (inBins x _) = nBins x
size (c ×ᶜ d)     = size c ℕ.* size d

cellOf : Cells ys → ORow ys → ℕ
cellOf inOne        y = 0
cellOf (inBins x e) y = binOf x (evalExpr nominal (asRow y) e)
cellOf (c ×ᶜ d)     y = cellOf c y ℕ.* size d ℕ.+ cellOf d y

------------------------------------------------------------------------
-- The meaning
------------------------------------------------------------------------

module _ (W : Written ys) (θ : ORow (inputs W)) where

  -- What one value adds to the sums of its cell.
  eachOf : ℚ × ORow ys → Vec ℚ (length (sums W))
  eachOf (w , y) =
    toVec (sums W) (evalExprs nominal (bindRow (w ORow.∷ y) (asRow θ)) (each W))

  -- The function in each cell.
  endOf : Vec ℚ (length (sums W)) → Vec ℚ (length (keeps W))
  endOf s =
    toVec (keeps W) (evalExprs nominal (bindRow (fromVec (sums W) s) (asRow θ)) (end W))

  inCell : ℕ → ℚ × ORow ys → Vec ℚ (length (sums W))
  inCell c e =
    if cellOf (cells W) (proj₂ e) ≡ᵇ c then eachOf e else replicate _ 0ℚ

  -- The homomorphism into `cells → ℚᵏ`.
  sumsOf : List (ℚ × ORow ys) → ℕ → Vec ℚ (length (sums W))
  sumsOf bag c = foldr (zipWith _+_) (replicate _ 0ℚ) (map (inCell c) bag)

  sumsOf-↭ : ∀ {xs ys} → xs ↭ ys → ∀ c → sumsOf xs c ≡ sumsOf ys c
  sumsOf-↭ p c = foldr-↭ (vecs (length (sums W))) (map⁺ (inCell c) p)

  output : Output (ORow ys)
  output = record
    { values = Pointwise.commutativeMonoid ℕ (vecs (length (keeps W)))
    ; of     = λ bag c → endOf (sumsOf bag c)
    ; of-↭   = λ p c → cong endOf (sumsOf-↭ p c)
    }

------------------------------------------------------------------------
-- The check is sound
------------------------------------------------------------------------

-- The first `n` numbers of a row are zero.
Zeros : ∀ {Γ} → ℕ → Row Γ → Set
Zeros {Γ} n r = (x : Ref Γ (val num)) → (refIndex x <ᵇ n) ≡ true → lookupRow r x ≡ 0ℚ

private
  ∧-true : ∀ a {b} → a ∧ b ≡ true → a ≡ true × b ≡ true
  ∧-true true p = refl , p

vanishes-sound : ∀ {Γ} u n (r : Row Γ) → Zeros n r → (e : Expr Γ num)
               → vanishes n e ≡ true → evalExpr u r e ≡ 0ℚ
vanishes-sound u n r z (col x) p = z x p
vanishes-sound u n r z (lit d) p with toℚ d ℚP.≟ 0ℚ
... | yes q = q
vanishes-sound u n r z (add a b) p =
  let pa , pb = ∧-true (vanishes n a) p
  in trans (cong₂ _+_ (vanishes-sound u n r z a pa) (vanishes-sound u n r z b pb))
           (ℚP.+-identityˡ 0ℚ)
vanishes-sound u n r z (mul a b) p = either (vanishes n a) refl p
  where
    either : ∀ va → vanishes n a ≡ va → va ∨ vanishes n b ≡ true
           → evalExpr u r a * evalExpr u r b ≡ 0ℚ
    either true  q _ =
      trans (cong (_* evalExpr u r b) (vanishes-sound u n r z a q))
            (ℚP.*-zeroˡ (evalExpr u r b))
    either false _ q =
      trans (cong (evalExpr u r a *_) (vanishes-sound u n r z b q))
            (ℚP.*-zeroʳ (evalExpr u r a))
vanishes-sound u n r z (ite c a b) p =
  let pa , pb = ∧-true (vanishes n a) p
  in pick (evalExpr u r c) (vanishes-sound u n r z a pa) (vanishes-sound u n r z b pb)
  where
    pick : ∀ (t : Bool) {x y : ℚ} → x ≡ 0ℚ → y ≡ 0ℚ → (if t then x else y) ≡ 0ℚ
    pick true  q _ = q
    pick false _ q = q
vanishes-sound u n r z (varied q s a b) p =
  let pa , pb = ∧-true (vanishes n a) p
  in pick (active u q s) (vanishes-sound u n r z b pb) (vanishes-sound u n r z a pa)
  where
    pick : ∀ (t : Bool) {x y : ℚ} → x ≡ 0ℚ → y ≡ 0ℚ → (if t then x else y) ≡ 0ℚ
    pick true  q _ = q
    pick false _ q = q

private
  allVanish-sound : ∀ {Γ} u ns n (r : Row Γ) → Zeros n r → (es : Exprs Γ (nums ns))
                  → allVanish n es ≡ true
                  → toVec ns (evalExprs u r es) ≡ replicate (length ns) 0ℚ
  allVanish-sound u []       n r z done         p = refl
  allVanish-sound u (_ ∷ ns) n r z (_ ≔ e ⨾ es) p =
    let pe , pes = ∧-true (vanishes n e) p
    in cong₂ _∷_ (vanishes-sound u n r z e pe) (allVanish-sound u ns n r z es pes)

  zero-row : ∀ ns {Γ} (r : Row Γ)
           → Zeros (length ns) (bindRow (fromVec ns (replicate (length ns) 0ℚ)) r)
  zero-row []       r x         ()
  zero-row (_ ∷ ns) r here      _ = refl
  zero-row (_ ∷ ns) r (there x) p = zero-row ns r x p

  -- The last condition of `wellFormed`.
  last-true : ∀ a b c d → a ∧ b ∧ c ∧ d ≡ true → d ≡ true
  last-true true true true d p = p

end-zero : (W : Written ys) (θ : ORow (inputs W))
         → endOf W θ (replicate _ 0ℚ) ≡ replicate _ 0ℚ
end-zero W θ =
  allVanish-sound nominal (keeps W) (length (sums W)) _
    (zero-row (sums W) (asRow θ)) (end W)
    (last-true (cellsVars (cells W)) (null (exprsVars (each W))) (null (exprsVars (end W)))
               (allVanish (length (sums W)) (end W)) (Equivalence.to T-≡ (ok W)))

output-skips : (W : Written ys) (θ : ORow (inputs W)) → Skips (output W θ)
output-skips W θ _ = end-zero W θ
