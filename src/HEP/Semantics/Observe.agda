{-# OPTIONS --without-K --safe #-}

-- Observations of an event with values in a commutative monoid `X`, as a
-- presheaf `𝕆` on `𝕂`. A step acts by adding up over the rows it gives. A
-- homomorphism `X → Y` acts on observations, naturally (`post`).
--
-- The monoid of observations is the standard library's pointwise one. Ours is
-- adding up over a weighted list.
module HEP.Semantics.Observe where

open import Algebra.Bundles using (CommutativeMonoid)
import Algebra.Construct.Pointwise as Pointwise
import Algebra.Properties.CommutativeSemigroup as CSemigroup
open import Data.List.Base using (List; []; _∷_; [_]; _++_)
open import Data.Product.Base using (_,_)
open import Level using (0ℓ)
open import Relation.Binary.PropositionalEquality using (refl; sym; cong)

open import Categories.Category.Core using (Category)
open import Categories.Functor using (_∘F_)
open import Categories.Functor.Core using (Functor)
open import Categories.NaturalTransformation.Core using (NaturalTransformation; ntHelper)

open import HEP.Category.CMon
open import HEP.DSL.Types using (Schema; Row)
open import HEP.DSL.Variations using (Universe)
open import HEP.Semantics.Weighted
open import HEP.DSL.Analysis using (module FreeAnalyses)
open import HEP.Semantics.Generators using (𝕂; 𝕄; ∘-extend)
open FreeAnalyses using (𝕊)

private variable
  A B : Set

module Output (X : CommutativeMonoid 0ℓ 0ℓ) where
  private module X = CommutativeMonoid X
  open X using (_∙_; _≈_)
  open CSemigroup X.commutativeSemigroup using (interchange)

  add : (W → A → X.Carrier) → W → Weighted A → X.Carrier
  add o w []            = X.ε
  add o w ((v , a) ∷ m) = o (w · v) a ∙ add o w m

  add-cong : {o o′ : W → A → X.Carrier} → (∀ w a → o w a ≈ o′ w a) → ∀ w m → add o w m ≈ add o′ w m
  add-cong p w []            = X.refl
  add-cong p w ((v , a) ∷ m) = X.∙-cong (p _ a) (add-cong p w m)

  add-ε : ∀ w (m : Weighted A) → add (λ _ _ → X.ε) w m ≈ X.ε
  add-ε w []      = X.refl
  add-ε w (_ ∷ m) = X.trans (X.identityˡ _) (add-ε w m)

  -- Here commutativity is needed: a loop over a sum is the sum of the loops.
  add-∙ : (o o′ : W → A → X.Carrier) → ∀ w m
        → add (λ v a → o v a ∙ o′ v a) w m ≈ add o w m ∙ add o′ w m
  add-∙ o o′ w []            = X.sym (X.identityˡ _)
  add-∙ o o′ w ((v , a) ∷ m) = X.trans (X.∙-congˡ (add-∙ o o′ w m)) (interchange _ _ _ _)

  private
    add-++ : (o : W → A → X.Carrier) → ∀ w m n → add o w (m ++ n) ≈ add o w m ∙ add o w n
    add-++ o w []      n = X.sym (X.identityˡ _)
    add-++ o w (_ ∷ m) n = X.trans (X.∙-congˡ (add-++ o w m n)) (X.sym (X.assoc _ _ _))

    add-stamp : (o : W → A → X.Carrier) → ∀ w v m → add o w (stamp v m) ≈ add o (w · v) m
    add-stamp o w v []            = X.refl
    add-stamp o w v ((x , a) ∷ m) =
      X.∙-cong (X.reflexive (cong (λ z → o z a) (sym (·-assoc w v x)))) (add-stamp o w v m)

    add-one : (o : W → A → X.Carrier) → ∀ w a → add o w [ 𝟏 , a ] ≈ o w a
    add-one o w a = X.trans (X.identityʳ _) (X.reflexive (cong (λ z → o z a) (·-identityʳ w)))

  add-extend : (o : W → B → X.Carrier) (f : A → Weighted B) → ∀ w m
             → add o w (extend f m) ≈ add (λ v a → add o v (f a)) w m
  add-extend o f w []            = X.refl
  add-extend o f w ((v , a) ∷ m) =
    X.trans (add-++ o w (stamp v (f a)) (extend f m))
            (X.∙-cong (add-stamp o w v (f a)) (add-extend o f w m))

  observations : Schema → CommutativeMonoid 0ℓ 0ℓ
  observations Γ = Pointwise.commutativeMonoid W (Pointwise.commutativeMonoid (Row Γ) X)

  𝕆 : Functor (Category.op 𝕂) CMon
  𝕆 = record
    { F₀ = observations
    ; F₁ = λ {Δ} {Γ} k → hom {observations Δ} {observations Γ}
        (λ o w r → add o w (k r))
        (λ p w r → add-cong p w (k r))
        (λ w r → add-ε w (k r))
        (λ o p w r → add-∙ o p w (k r))
    ; identity = λ o w r → add-one o w r
    ; homomorphism = λ {_} {_} {_} {f} {g} o w r →
        X.trans (X.reflexive (cong (add o w) (∘-extend f g r))) (add-extend o f w (g r))
    ; F-resp-≈ = λ p o w r → X.reflexive (cong (add o w) (p r)) }

  -- The same, on syntactic steps.
  outputs : Universe → Functor (Category.op 𝕊) CMon
  outputs u = 𝕆 ∘F Functor.op (𝕄 u)

module Post {X Y : CommutativeMonoid 0ℓ 0ℓ} (h : Category._⇒_ CMon X Y) where
  private module Y = CommutativeMonoid Y
          module OX = Output X
          module OY = Output Y

  add-post : (o : W → A → CM.Carrier X) → ∀ w m
           → ⟦ h ⟧ʰ (OX.add o w m) Y.≈ OY.add (λ v a → ⟦ h ⟧ʰ (o v a)) w m
  add-post o w []            = ε-homo h
  add-post o w ((v , a) ∷ m) = Y.trans (homo h _ _) (Y.∙-congˡ (add-post o w m))

  post : NaturalTransformation OX.𝕆 OY.𝕆
  post = ntHelper record
    { η = λ Γ → hom {OX.observations Γ} {OY.observations Γ} (λ o w r → ⟦ h ⟧ʰ (o w r))
        (λ p w r → ⟦⟧-cong h (p w r)) (λ _ _ → ε-homo h) (λ _ _ _ _ → homo h _ _)
    ; commute = λ k o w r → add-post o w (k r) }
