{-# OPTIONS --without-K --safe #-}

-- Renamings (`docs/Language.md`) and their action on expressions. A
-- renaming from `Δ` into `Γ` gives, for each column of `Δ`, a column of `Γ` that
-- can stand for it (`Source`): one of the same type, or a collection of the same
-- fields with a maximum that is not larger. Identity and composite renamings act
-- as the identity and the composite (`rename-id`, `rename-∘`), as equalities of
-- syntax.
--
-- The action on analyses is in `HEP.DSL.Rename`, which re-exports this module.
module HEP.DSL.Renaming where

open import Data.List.Base using (List; []; _∷_) renaming (_++_ to _++ˡ_)
open import Data.Nat.Base using (ℕ; _≤_; _≤ᵇ_)
import Data.Nat.Properties as ℕP
open import Data.Bool.Base using (T)
open import Data.Product.Base using (_,_)
open import Relation.Binary.PropositionalEquality
  using (_≡_; refl; sym; trans; cong; cong₂)

open import HEP.DSL.Types
open import HEP.DSL.Expr
  using (Expr; Exprs; col; lit; litB; add; mul; ge; eqN; andB; orB; notB; ite;
         varied; fold; done; _≔_⨾_)

private variable
  Γ Δ Θ : Schema
  τ     : BTy
  c     : CTy
  fs    : Fields

------------------------------------------------------------------------
-- What can stand for a column
------------------------------------------------------------------------

-- A collection of `Γ` with at most `n` objects. Every list of at most `m` is one
-- of at most `n ≥ m`, and not the other way round.
record Within (Γ : Schema) (n : ℕ) (fs : Fields) : Set where
  constructor within
  field
    {bound} : ℕ
    source  : Ref Γ (objs bound fs)
    .below  : bound ≤ n

open Within public using (source)

relax : ∀ {m n} → .(m ≤ n) → Within Γ m fs → Within Γ n fs
relax p (within x q) = within x (ℕP.≤-trans q p)

Source : Schema → CTy → Set
Source Γ (val τ)     = Ref Γ (val τ)
Source Γ (objs n fs) = Within Γ n fs

-- A collection of known maximum, for one of a larger known maximum.
passed : ∀ {m n} → Ref Γ (objs m fs) → {_ : T (m ≤ᵇ n)} → Within Γ n fs
passed {m = m} {n} x {p} = within x (ℕP.≤ᵇ⇒≤ m n p)

-- A column stands for itself, and this is transitive.
itself : Ref Γ c → Source Γ c
itself {c = val _}    x = x
itself {c = objs _ _} x = within x ℕP.≤-refl

through : (∀ {c} → Ref Δ c → Source Γ c) → Source Δ c → Source Γ c
through {c = val _}    f x            = f x
through {c = objs _ _} f (within x p) = relax p (f x)

past₁ : ∀ {d} → Source Γ c → Source (d ∷ Γ) c
past₁ {c = val _}    x            = there x
past₁ {c = objs _ _} (within x p) = within (there x) p

pastAll : ∀ vs → Source Γ c → Source (vars vs ++ˡ Γ) c
pastAll []       x = x
pastAll (_ ∷ vs) x = past₁ (pastAll vs x)

-- What a row holds there.
lookupSource : Row Γ → Source Γ c → ⟦ c ⟧ᶜ
lookupSource {c = val _}    r x            = lookupRow r x
lookupSource {c = objs _ _} r (within x p) = loosen p (lookupRow r x)

lookup-itself : (r : Row Γ) (x : Ref Γ c) → lookupSource r (itself x) ≡ lookupRow r x
lookup-itself {c = val _}    r x = refl
lookup-itself {c = objs _ _} r x = refl

lookup-past₁ : ∀ {d} (v : ⟦ colType d ⟧ᶜ) (r : Row Γ) (x : Source Γ c)
             → lookupSource {Γ = d ∷ Γ} (v ∷ r) (past₁ x) ≡ lookupSource r x
lookup-past₁ {c = val _}    v r x = refl
lookup-past₁ {c = objs _ _} v r x = refl

lookup-pastAll : ∀ vs (w : ORow vs) (r : Row Γ) (x : Source Γ c)
               → lookupSource (bindRow w r) (pastAll vs x) ≡ lookupSource r x
lookup-pastAll []       []      r x = refl
lookup-pastAll (_ ∷ vs) (v ∷ w) r x =
  trans (lookup-past₁ v (bindRow w r) (pastAll vs x)) (lookup-pastAll vs w r x)

private
  itself-there : ∀ {d} (x : Ref Γ c) → itself {Γ = d ∷ Γ} (there x) ≡ past₁ (itself x)
  itself-there {c = val _}    x = refl
  itself-there {c = objs _ _} x = refl

  through-itself : (f : ∀ {c} → Ref Δ c → Source Γ c) (x : Ref Δ c)
                 → through f (itself x) ≡ f x
  through-itself {c = val _}    f x = refl
  through-itself {c = objs _ _} f x = refl

  itself-through : (x : Source Γ c) → through itself x ≡ x
  itself-through {c = val _}    x = refl
  itself-through {c = objs _ _} x = refl

  through-cong : (f g : ∀ {c} → Ref Δ c → Source Γ c) → (∀ {c} (x : Ref Δ c) → f x ≡ g x)
               → (x : Source Δ c) → through f x ≡ through g x
  through-cong {c = val _}    f g p x            = p x
  through-cong {c = objs _ _} f g p (within x q) =
    cong (relax q) (p x)

  through-through : (f : ∀ {c} → Ref Δ c → Source Γ c) (g : ∀ {c} → Ref Θ c → Source Δ c)
                    (x : Source Θ c) → through f (through g x) ≡ through (λ y → through f (g y)) x
  through-through {c = val _}    f g x = refl
  through-through {c = objs _ _} f g x = refl

  through-past₁ : ∀ {d} (f : ∀ {c} → Ref Δ c → Source Γ c) (g : ∀ {c} → Ref (d ∷ Δ) c → Source (d ∷ Γ) c)
                → (∀ {c} (x : Ref Δ c) → g (there x) ≡ past₁ (f x))
                → (x : Source Δ c) → through g (past₁ x) ≡ past₁ (through f x)
  through-past₁ {c = val _}    f g p x            = p x
  through-past₁ {c = objs _ _} f g p (within x q) =
    cong (relax q) (p x)

------------------------------------------------------------------------
-- Renamings
------------------------------------------------------------------------

-- What stands in `Γ` for each column of `Δ`.
data Ren (Γ : Schema) : Schema → Set where
  []  : Ren Γ []
  _∷_ : ∀ {n c Δ} → Source Γ c → Ren Γ Δ → Ren Γ (column n c ∷ Δ)

infixr 5 _∷_

ren : Ren Γ Δ → Ref Δ c → Source Γ c
ren (x ∷ _) here      = x
ren (_ ∷ ρ) (there y) = ren ρ y

tabulate : ∀ Δ → (∀ {c} → Ref Δ c → Source Γ c) → Ren Γ Δ
tabulate []               f = []
tabulate (column _ _ ∷ Δ) f = f here ∷ tabulate Δ (λ x → f (there x))

ren-tabulate : ∀ Δ (f : ∀ {c} → Ref Δ c → Source Γ c) (x : Ref Δ c)
             → ren (tabulate Δ f) x ≡ f x
ren-tabulate (_ ∷ Δ) f here      = refl
ren-tabulate (_ ∷ Δ) f (there x) = ren-tabulate Δ (λ y → f (there y)) x

-- A renaming is data, so renamings that agree on every column are equal.
ren-ext : (ρ σ : Ren Γ Δ) → (∀ {c} (x : Ref Δ c) → ren ρ x ≡ ren σ x) → ρ ≡ σ
ren-ext []      []      p = refl
ren-ext (x ∷ ρ) (y ∷ σ) p = cong₂ _∷_ (p here) (ren-ext ρ σ (λ z → p (there z)))

idʳ : Ren Γ Γ
idʳ {Γ} = tabulate Γ itself

-- In the order of arrows: `ρ : Γ → Δ`, then `σ : Δ → Θ`.
_∘ʳ_ : Ren Γ Δ → Ren Δ Θ → Ren Γ Θ
_∘ʳ_ {Θ = Θ} ρ σ = tabulate Θ (λ x → through (ren ρ) (ren σ x))

ren-id : (x : Ref Γ c) → ren idʳ x ≡ itself x
ren-id {Γ} = ren-tabulate Γ itself

ren-∘ : (ρ : Ren Γ Δ) (σ : Ren Δ Θ) (x : Ref Θ c) → ren (ρ ∘ʳ σ) x ≡ through (ren ρ) (ren σ x)
ren-∘ {Θ = Θ} ρ σ = ren-tabulate Θ (λ y → through (ren ρ) (ren σ y))

through-id : (x : Source Γ c) → through (ren idʳ) x ≡ x
through-id x = trans (through-cong _ _ ren-id x) (itself-through x)

through-∘ : (ρ : Ren Γ Δ) (σ : Ren Δ Θ) (x : Source Θ c)
          → through (ren (ρ ∘ʳ σ)) x ≡ through (ren ρ) (through (ren σ) x)
through-∘ ρ σ x = trans (through-cong _ _ (ren-∘ ρ σ) x) (sym (through-through (ren ρ) (ren σ) x))

------------------------------------------------------------------------
-- The scalar columns
------------------------------------------------------------------------

toScalar : ∀ Γ → Ref Γ (val τ) → Ref (scalars Γ) (val τ)
toScalar (column _ (val _) ∷ Γ)  here      = here
toScalar (column _ (val _) ∷ Γ)  (there x) = there (toScalar Γ x)
toScalar (column _ (objs _ _) ∷ Γ) (there x) = toScalar Γ x

private
  scalarsᶠ : ∀ Γ Δ → (∀ {c} → Ref Δ c → Source Γ c)
           → Ref (scalars Δ) c → Source (scalars Γ) c
  scalarsᶠ Γ (column _ (val _) ∷ Δ)  f here      = toScalar Γ (f here)
  scalarsᶠ Γ (column _ (val _) ∷ Δ)  f (there x) = scalarsᶠ Γ Δ (λ y → f (there y)) x
  scalarsᶠ Γ (column _ (objs _ _) ∷ Δ) f x         = scalarsᶠ Γ Δ (λ y → f (there y)) x

  scalarsᶠ-cong : ∀ Δ (f g : ∀ {c} → Ref Δ c → Source Γ c)
                → (∀ {c} (x : Ref Δ c) → f x ≡ g x)
                → (x : Ref (scalars Δ) c) → scalarsᶠ Γ Δ f x ≡ scalarsᶠ Γ Δ g x
  scalarsᶠ-cong {Γ} (column _ (val _) ∷ Δ) f g p here = cong (toScalar Γ) (p here)
  scalarsᶠ-cong (column _ (val _) ∷ Δ) f g p (there x) =
    scalarsᶠ-cong Δ _ _ (λ y → p (there y)) x
  scalarsᶠ-cong (column _ (objs _ _) ∷ Δ) f g p x =
    scalarsᶠ-cong Δ _ _ (λ y → p (there y)) x

  scalarsᶠ-toScalar : ∀ Δ (f : ∀ {c} → Ref Δ c → Source Γ c) (x : Ref Δ (val τ))
                    → scalarsᶠ Γ Δ f (toScalar Δ x) ≡ toScalar Γ (f x)
  scalarsᶠ-toScalar (column _ (val _) ∷ Δ) f here = refl
  scalarsᶠ-toScalar (column _ (val _) ∷ Δ) f (there x) = scalarsᶠ-toScalar Δ _ x
  scalarsᶠ-toScalar (column _ (objs _ _) ∷ Δ) f (there x) = scalarsᶠ-toScalar Δ _ x

  -- Weakening past a column that `scalars` keeps, or drops.
  scalarsᶠ-there : ∀ {n σ} Δ (f : ∀ {c} → Ref Δ c → Source Γ c) (x : Ref (scalars Δ) c)
                 → scalarsᶠ (column n (val σ) ∷ Γ) Δ (λ y → past₁ (f y)) x
                   ≡ past₁ (scalarsᶠ Γ Δ f x)
  scalarsᶠ-there (column _ (val _) ∷ Δ)  f here      = refl
  scalarsᶠ-there (column _ (val _) ∷ Δ)  f (there x) = scalarsᶠ-there Δ _ x
  scalarsᶠ-there (column _ (objs _ _) ∷ Δ) f x         = scalarsᶠ-there Δ _ x

  scalarsᶠ-skip : ∀ {n m gs} Δ (f : ∀ {c} → Ref Δ c → Source Γ c) (x : Ref (scalars Δ) c)
                → scalarsᶠ (column n (objs m gs) ∷ Γ) Δ (λ y → past₁ (f y)) x
                  ≡ scalarsᶠ Γ Δ f x
  scalarsᶠ-skip (column _ (val _) ∷ Δ)  f here      = refl
  scalarsᶠ-skip (column _ (val _) ∷ Δ)  f (there x) = scalarsᶠ-skip Δ _ x
  scalarsᶠ-skip (column _ (objs _ _) ∷ Δ) f x         = scalarsᶠ-skip Δ _ x

  scalarsᶠ-id : ∀ Γ (x : Ref (scalars Γ) c) → scalarsᶠ Γ Γ itself x ≡ itself x
  scalarsᶠ-id (column _ (val _) ∷ Γ) here = refl
  scalarsᶠ-id (column _ (val _) ∷ Γ) (there x) =
    trans (scalarsᶠ-cong Γ _ _ itself-there x)
      (trans (scalarsᶠ-there Γ itself x)
        (trans (cong past₁ (scalarsᶠ-id Γ x)) (sym (itself-there x))))
  scalarsᶠ-id (column _ (objs _ _) ∷ Γ) x =
    trans (scalarsᶠ-cong Γ _ _ itself-there x) (trans (scalarsᶠ-skip Γ itself x) (scalarsᶠ-id Γ x))

  scalarsᶠ-∘ : ∀ Θ (f : ∀ {c} → Ref Δ c → Source Γ c) (g : ∀ {c} → Ref Θ c → Source Δ c)
                 (x : Ref (scalars Θ) c)
             → scalarsᶠ Γ Θ (λ y → through f (g y)) x ≡ through (scalarsᶠ Γ Δ f) (scalarsᶠ Δ Θ g x)
  scalarsᶠ-∘ (column _ (val _) ∷ Θ) f g here =
    sym (scalarsᶠ-toScalar _ f (g here))
  scalarsᶠ-∘ (column _ (val _) ∷ Θ) f g (there x) = scalarsᶠ-∘ Θ f _ x
  scalarsᶠ-∘ (column _ (objs _ _) ∷ Θ) f g x = scalarsᶠ-∘ Θ f _ x

------------------------------------------------------------------------
-- Lifting under an object's fields, and under bound values
------------------------------------------------------------------------

-- The column map of `innerʳ`: fields stay, event scalars are renamed.
private
  innerᶠ : ∀ {Γ Δ} fs → (∀ {c} → Ref Δ c → Source Γ c)
         → Ref (inner fs Δ) c → Source (inner fs Γ) c
  innerᶠ {Γ = Γ} {Δ = Δ} [] f x = scalarsᶠ Γ Δ f x
  innerᶠ (_ ∷ fs) f here      = here
  innerᶠ (_ ∷ fs) f (there x) = past₁ (innerᶠ fs f x)

  underᶠ : ∀ vs → (∀ {c} → Ref Δ c → Source Γ c)
         → Ref (vars vs ++ˡ Δ) c → Source (vars vs ++ˡ Γ) c
  underᶠ []       f x         = f x
  underᶠ (_ ∷ vs) f here      = here
  underᶠ (_ ∷ vs) f (there x) = past₁ (underᶠ vs f x)

innerʳ : ∀ fs → Ren Γ Δ → Ren (inner fs Γ) (inner fs Δ)
innerʳ {Δ = Δ} fs ρ = tabulate (inner fs Δ) (innerᶠ fs (ren ρ))

underʳ : ∀ vs → Ren Γ Δ → Ren (vars vs ++ˡ Γ) (vars vs ++ˡ Δ)
underʳ {Δ = Δ} vs ρ = tabulate (vars vs ++ˡ Δ) (underᶠ vs (ren ρ))

-- What the liftings do, column by column.
ren-inner-[] : (ρ : Ren Γ Δ) (x : Ref (inner [] Δ) c)
             → ren (innerʳ [] ρ) x ≡ scalarsᶠ Γ Δ (ren ρ) x
ren-inner-[] {Δ = Δ} ρ = ren-tabulate (scalars Δ) (innerᶠ [] (ren ρ))

ren-inner-here : ∀ {n σ} fs (ρ : Ren Γ Δ)
               → ren (innerʳ ((n , σ) ∷ fs) ρ) here ≡ here
ren-inner-here fs ρ = refl

private
  ren-inner : ∀ fs (ρ : Ren Γ Δ) (x : Ref (inner fs Δ) c)
            → ren (innerʳ fs ρ) x ≡ innerᶠ fs (ren ρ) x
  ren-inner {Δ = Δ} fs ρ = ren-tabulate (inner fs Δ) (innerᶠ fs (ren ρ))

  ren-under : ∀ vs (ρ : Ren Γ Δ) (x : Ref (vars vs ++ˡ Δ) c)
            → ren (underʳ vs ρ) x ≡ underᶠ vs (ren ρ) x
  ren-under {Δ = Δ} vs ρ = ren-tabulate (vars vs ++ˡ Δ) (underᶠ vs (ren ρ))

ren-inner-there : ∀ {n σ} fs (ρ : Ren Γ Δ) (x : Ref (inner fs Δ) c)
                → ren (innerʳ ((n , σ) ∷ fs) ρ) (there x) ≡ past₁ (ren (innerʳ fs ρ) x)
ren-inner-there {n = n} {σ} fs ρ x =
  trans (ren-inner ((n , σ) ∷ fs) ρ (there x)) (cong past₁ (sym (ren-inner fs ρ x)))

-- A scalar column keeps being one.
ren-inner-toScalar : (ρ : Ren Γ Δ) (x : Ref Δ (val τ))
                   → ren (innerʳ [] ρ) (toScalar Δ x) ≡ toScalar Γ (ren ρ x)
ren-inner-toScalar {Δ = Δ} ρ x =
  trans (ren-inner-[] ρ (toScalar Δ x)) (scalarsᶠ-toScalar Δ (ren ρ) x)

ren-under-[] : (ρ : Ren Γ Δ) (x : Ref Δ c) → ren (underʳ [] ρ) x ≡ ren ρ x
ren-under-[] ρ x = ren-under [] ρ x

ren-under-here : ∀ {v} vs (ρ : Ren Γ Δ) → ren (underʳ (v ∷ vs) ρ) here ≡ here
ren-under-here vs ρ = refl

ren-under-there : ∀ {v} vs (ρ : Ren Γ Δ) (x : Ref (vars vs ++ˡ Δ) c)
                → ren (underʳ (v ∷ vs) ρ) (there x) ≡ past₁ (ren (underʳ vs ρ) x)
ren-under-there {v = v} vs ρ x =
  trans (ren-under (v ∷ vs) ρ (there x)) (cong past₁ (sym (ren-under vs ρ x)))

private
  innerᶠ-cong : ∀ fs (f g : ∀ {c} → Ref Δ c → Source Γ c)
              → (∀ {c} (x : Ref Δ c) → f x ≡ g x)
              → (x : Ref (inner fs Δ) c) → innerᶠ fs f x ≡ innerᶠ fs g x
  innerᶠ-cong []       f g p x         = scalarsᶠ-cong _ f g p x
  innerᶠ-cong (_ ∷ fs) f g p here      = refl
  innerᶠ-cong (_ ∷ fs) f g p (there x) = cong past₁ (innerᶠ-cong fs f g p x)

  innerᶠ-id : ∀ fs (x : Ref (inner fs Γ) c) → innerᶠ fs itself x ≡ itself x
  innerᶠ-id {Γ = Γ} [] x = scalarsᶠ-id Γ x
  innerᶠ-id (_ ∷ fs) here      = refl
  innerᶠ-id (_ ∷ fs) (there x) = trans (cong past₁ (innerᶠ-id fs x)) (sym (itself-there x))

  innerᶠ-∘ : ∀ fs (f : ∀ {c} → Ref Δ c → Source Γ c) (g : ∀ {c} → Ref Θ c → Source Δ c)
               (x : Ref (inner fs Θ) c)
           → innerᶠ fs (λ y → through f (g y)) x ≡ through (innerᶠ fs f) (innerᶠ fs g x)
  innerᶠ-∘ []       f g x         = scalarsᶠ-∘ _ f g x
  innerᶠ-∘ (_ ∷ fs) f g here      = refl
  innerᶠ-∘ (_ ∷ fs) f g (there x) =
    trans (cong past₁ (innerᶠ-∘ fs f g x)) (sym (through-past₁ (innerᶠ fs f) _ (λ _ → refl) (innerᶠ fs g x)))

  underᶠ-cong : ∀ vs (f g : ∀ {c} → Ref Δ c → Source Γ c)
              → (∀ {c} (x : Ref Δ c) → f x ≡ g x)
              → (x : Ref (vars vs ++ˡ Δ) c) → underᶠ vs f x ≡ underᶠ vs g x
  underᶠ-cong []       f g p x         = p x
  underᶠ-cong (_ ∷ vs) f g p here      = refl
  underᶠ-cong (_ ∷ vs) f g p (there x) = cong past₁ (underᶠ-cong vs f g p x)

  underᶠ-id : ∀ vs (x : Ref (vars vs ++ˡ Γ) c) → underᶠ vs itself x ≡ itself x
  underᶠ-id []       x         = refl
  underᶠ-id (_ ∷ vs) here      = refl
  underᶠ-id (_ ∷ vs) (there x) = trans (cong past₁ (underᶠ-id vs x)) (sym (itself-there x))

  underᶠ-∘ : ∀ vs (f : ∀ {c} → Ref Δ c → Source Γ c) (g : ∀ {c} → Ref Θ c → Source Δ c)
               (x : Ref (vars vs ++ˡ Θ) c)
           → underᶠ vs (λ y → through f (g y)) x ≡ through (underᶠ vs f) (underᶠ vs g x)
  underᶠ-∘ []       f g x         = refl
  underᶠ-∘ (_ ∷ vs) f g here      = refl
  underᶠ-∘ (_ ∷ vs) f g (there x) =
    trans (cong past₁ (underᶠ-∘ vs f g x)) (sym (through-past₁ (underᶠ vs f) _ (λ _ → refl) (underᶠ vs g x)))

innerʳ-id : ∀ fs → innerʳ fs (idʳ {Γ}) ≡ idʳ
innerʳ-id fs = ren-ext _ _ λ x →
  trans (ren-inner fs idʳ x)
    (trans (innerᶠ-cong fs _ itself ren-id x)
      (trans (innerᶠ-id fs x) (sym (ren-id x))))

underʳ-id : ∀ vs → underʳ vs (idʳ {Γ}) ≡ idʳ
underʳ-id vs = ren-ext _ _ λ x →
  trans (ren-under vs idʳ x)
    (trans (underᶠ-cong vs _ itself ren-id x)
      (trans (underᶠ-id vs x) (sym (ren-id x))))

innerʳ-∘ : ∀ fs (ρ : Ren Γ Δ) (σ : Ren Δ Θ)
         → innerʳ fs (ρ ∘ʳ σ) ≡ innerʳ fs ρ ∘ʳ innerʳ fs σ
innerʳ-∘ fs ρ σ = ren-ext _ _ λ x →
  trans (ren-inner fs (ρ ∘ʳ σ) x)
    (trans (innerᶠ-cong fs _ _ (ren-∘ ρ σ) x)
      (trans (innerᶠ-∘ fs (ren ρ) (ren σ) x)
        (sym (trans (ren-∘ (innerʳ fs ρ) (innerʳ fs σ) x)
          (trans (through-cong _ _ (ren-inner fs ρ) _) (cong (through (innerᶠ fs (ren ρ))) (ren-inner fs σ x)))))))

underʳ-∘ : ∀ vs (ρ : Ren Γ Δ) (σ : Ren Δ Θ)
         → underʳ vs (ρ ∘ʳ σ) ≡ underʳ vs ρ ∘ʳ underʳ vs σ
underʳ-∘ vs ρ σ = ren-ext _ _ λ x →
  trans (ren-under vs (ρ ∘ʳ σ) x)
    (trans (underᶠ-cong vs _ _ (ren-∘ ρ σ) x)
      (trans (underᶠ-∘ vs (ren ρ) (ren σ) x)
        (sym (trans (ren-∘ (underʳ vs ρ) (underʳ vs σ) x)
          (trans (through-cong _ _ (ren-under vs ρ) _) (cong (through (underᶠ vs (ren ρ))) (ren-under vs σ x)))))))

------------------------------------------------------------------------
-- The action
------------------------------------------------------------------------

-- The `start`, `step` and `result` of a fold read schemas that do not mention
-- `Δ`, so only the collection and the items change.
rename  : Ren Γ Δ → Expr Δ τ → Expr Γ τ
renames : Ren Γ Δ → Exprs Δ fs → Exprs Γ fs
rename ρ (col x)        = col (ren ρ x)
rename ρ (lit d)        = lit d
rename ρ (litB b)       = litB b
rename ρ (add a b)      = add (rename ρ a) (rename ρ b)
rename ρ (mul a b)      = mul (rename ρ a) (rename ρ b)
rename ρ (ge a b)       = ge (rename ρ a) (rename ρ b)
rename ρ (eqN a b)      = eqN (rename ρ a) (rename ρ b)
rename ρ (andB a b)     = andB (rename ρ a) (rename ρ b)
rename ρ (orB a b)      = orB (rename ρ a) (rename ρ b)
rename ρ (notB a)       = notB (rename ρ a)
rename ρ (ite c t f)    = ite (rename ρ c) (rename ρ t) (rename ρ f)
rename ρ (varied p s a b) = varied p s (rename ρ a) (rename ρ b)
rename ρ (fold {fs} c items start step result) =
  fold (source (ren ρ c)) (renames (innerʳ fs ρ) items) start step result

renames ρ done         = done
renames ρ (n ≔ e ⨾ es) = n ≔ rename ρ e ⨾ renames ρ es

------------------------------------------------------------------------
-- Functoriality
------------------------------------------------------------------------

private
  cong₃ : ∀ {A B C D : Set} (f : A → B → C → D) {a a′ b b′ c c′}
        → a ≡ a′ → b ≡ b′ → c ≡ c′ → f a b c ≡ f a′ b′ c′
  cong₃ f refl refl refl = refl

rename-id  : (e : Expr Γ τ) → rename idʳ e ≡ e
renames-id : (es : Exprs Γ fs) → renames idʳ es ≡ es
rename-id (col x)        = cong col (ren-id x)
rename-id (lit d)        = refl
rename-id (litB b)       = refl
rename-id (add a b)      = cong₂ add (rename-id a) (rename-id b)
rename-id (mul a b)      = cong₂ mul (rename-id a) (rename-id b)
rename-id (ge a b)       = cong₂ ge (rename-id a) (rename-id b)
rename-id (eqN a b)      = cong₂ eqN (rename-id a) (rename-id b)
rename-id (andB a b)     = cong₂ andB (rename-id a) (rename-id b)
rename-id (orB a b)      = cong₂ orB (rename-id a) (rename-id b)
rename-id (notB a)       = cong notB (rename-id a)
rename-id (ite c t f)    = cong₃ ite (rename-id c) (rename-id t) (rename-id f)
rename-id (varied p s a b) = cong₂ (varied p s) (rename-id a) (rename-id b)
rename-id (fold {fs} c items start step result) =
  cong₂ (λ c′ i → fold (source c′) i start step result)
        (ren-id c)
        (trans (cong (λ σ → renames σ items) (innerʳ-id fs)) (renames-id items))
renames-id done         = refl
renames-id (n ≔ e ⨾ es) = cong₂ (n ≔_⨾_) (rename-id e) (renames-id es)

rename-∘  : (ρ : Ren Γ Δ) (σ : Ren Δ Θ) (e : Expr Θ τ)
          → rename (ρ ∘ʳ σ) e ≡ rename ρ (rename σ e)
renames-∘ : (ρ : Ren Γ Δ) (σ : Ren Δ Θ) (es : Exprs Θ fs)
          → renames (ρ ∘ʳ σ) es ≡ renames ρ (renames σ es)
rename-∘ ρ σ (col x)        = cong col (ren-∘ ρ σ x)
rename-∘ ρ σ (lit d)        = refl
rename-∘ ρ σ (litB b)       = refl
rename-∘ ρ σ (add a b)      = cong₂ add (rename-∘ ρ σ a) (rename-∘ ρ σ b)
rename-∘ ρ σ (mul a b)      = cong₂ mul (rename-∘ ρ σ a) (rename-∘ ρ σ b)
rename-∘ ρ σ (ge a b)       = cong₂ ge (rename-∘ ρ σ a) (rename-∘ ρ σ b)
rename-∘ ρ σ (eqN a b)      = cong₂ eqN (rename-∘ ρ σ a) (rename-∘ ρ σ b)
rename-∘ ρ σ (andB a b)     = cong₂ andB (rename-∘ ρ σ a) (rename-∘ ρ σ b)
rename-∘ ρ σ (orB a b)      = cong₂ orB (rename-∘ ρ σ a) (rename-∘ ρ σ b)
rename-∘ ρ σ (notB a)       = cong notB (rename-∘ ρ σ a)
rename-∘ ρ σ (ite c t f)    =
  cong₃ ite (rename-∘ ρ σ c) (rename-∘ ρ σ t) (rename-∘ ρ σ f)
rename-∘ ρ σ (varied p s a b) = cong₂ (varied p s) (rename-∘ ρ σ a) (rename-∘ ρ σ b)
rename-∘ ρ σ (fold {fs} c items start step result) =
  cong₂ (λ c′ i → fold (source c′) i start step result)
        (ren-∘ ρ σ c)
        (trans (cong (λ τ → renames τ items) (innerʳ-∘ fs ρ σ))
               (renames-∘ (innerʳ fs ρ) (innerʳ fs σ) items))
renames-∘ ρ σ done         = refl
renames-∘ ρ σ (n ≔ e ⨾ es) = cong₂ (n ≔_⨾_) (rename-∘ ρ σ e) (renames-∘ ρ σ es)
