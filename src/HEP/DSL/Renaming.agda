{-# OPTIONS --without-K --safe #-}

-- Renamings (`docs/Categories.md`, "Arrows") and their action on expressions. A
-- renaming from `Δ` into `Γ` gives, for each column of `Δ`, a column of `Γ` of
-- the same type. Identity and composite renamings act as the identity and the
-- composite (`rename-id`, `rename-∘`), as equalities of syntax.
--
-- The action on analyses is in `HEP.DSL.Rename`, which re-exports this module.
module HEP.DSL.Renaming where

open import Data.List.Base using (List; []; _∷_) renaming (_++_ to _++ˡ_)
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
-- Renamings
------------------------------------------------------------------------

-- One reference into `Γ` for each column of `Δ`.
data Ren (Γ : Schema) : Schema → Set where
  []  : Ren Γ []
  _∷_ : ∀ {n c Δ} → Ref Γ c → Ren Γ Δ → Ren Γ (column n c ∷ Δ)

infixr 5 _∷_

ren : Ren Γ Δ → Ref Δ c → Ref Γ c
ren (x ∷ _) here      = x
ren (_ ∷ ρ) (there y) = ren ρ y

tabulate : ∀ Δ → (∀ {c} → Ref Δ c → Ref Γ c) → Ren Γ Δ
tabulate []               f = []
tabulate (column _ _ ∷ Δ) f = f here ∷ tabulate Δ (λ x → f (there x))

ren-tabulate : ∀ Δ (f : ∀ {c} → Ref Δ c → Ref Γ c) (x : Ref Δ c)
             → ren (tabulate Δ f) x ≡ f x
ren-tabulate (_ ∷ Δ) f here      = refl
ren-tabulate (_ ∷ Δ) f (there x) = ren-tabulate Δ (λ y → f (there y)) x

-- A renaming is data, so renamings that agree on every column are equal.
ren-ext : (ρ σ : Ren Γ Δ) → (∀ {c} (x : Ref Δ c) → ren ρ x ≡ ren σ x) → ρ ≡ σ
ren-ext []      []      p = refl
ren-ext (x ∷ ρ) (y ∷ σ) p = cong₂ _∷_ (p here) (ren-ext ρ σ (λ z → p (there z)))

idʳ : Ren Γ Γ
idʳ {Γ} = tabulate Γ (λ x → x)

-- In the order of arrows: `ρ : Γ → Δ`, then `σ : Δ → Θ`.
_∘ʳ_ : Ren Γ Δ → Ren Δ Θ → Ren Γ Θ
_∘ʳ_ {Θ = Θ} ρ σ = tabulate Θ (λ x → ren ρ (ren σ x))

ren-id : (x : Ref Γ c) → ren idʳ x ≡ x
ren-id {Γ} = ren-tabulate Γ (λ y → y)

ren-∘ : (ρ : Ren Γ Δ) (σ : Ren Δ Θ) (x : Ref Θ c) → ren (ρ ∘ʳ σ) x ≡ ren ρ (ren σ x)
ren-∘ {Θ = Θ} ρ σ = ren-tabulate Θ (λ y → ren ρ (ren σ y))

------------------------------------------------------------------------
-- The scalar columns
------------------------------------------------------------------------

toScalar : ∀ Γ → Ref Γ (val τ) → Ref (scalars Γ) (val τ)
toScalar (column _ (val _) ∷ Γ)  here      = here
toScalar (column _ (val _) ∷ Γ)  (there x) = there (toScalar Γ x)
toScalar (column _ (objs _) ∷ Γ) (there x) = toScalar Γ x

private
  scalarsᶠ : ∀ Γ Δ → (∀ {c} → Ref Δ c → Ref Γ c)
           → Ref (scalars Δ) c → Ref (scalars Γ) c
  scalarsᶠ Γ (column _ (val _) ∷ Δ)  f here      = toScalar Γ (f here)
  scalarsᶠ Γ (column _ (val _) ∷ Δ)  f (there x) = scalarsᶠ Γ Δ (λ y → f (there y)) x
  scalarsᶠ Γ (column _ (objs _) ∷ Δ) f x         = scalarsᶠ Γ Δ (λ y → f (there y)) x

  scalarsᶠ-cong : ∀ Δ (f g : ∀ {c} → Ref Δ c → Ref Γ c)
                → (∀ {c} (x : Ref Δ c) → f x ≡ g x)
                → (x : Ref (scalars Δ) c) → scalarsᶠ Γ Δ f x ≡ scalarsᶠ Γ Δ g x
  scalarsᶠ-cong {Γ} (column _ (val _) ∷ Δ) f g p here = cong (toScalar Γ) (p here)
  scalarsᶠ-cong (column _ (val _) ∷ Δ) f g p (there x) =
    scalarsᶠ-cong Δ _ _ (λ y → p (there y)) x
  scalarsᶠ-cong (column _ (objs _) ∷ Δ) f g p x =
    scalarsᶠ-cong Δ _ _ (λ y → p (there y)) x

  scalarsᶠ-toScalar : ∀ Δ (f : ∀ {c} → Ref Δ c → Ref Γ c) (x : Ref Δ (val τ))
                    → scalarsᶠ Γ Δ f (toScalar Δ x) ≡ toScalar Γ (f x)
  scalarsᶠ-toScalar (column _ (val _) ∷ Δ) f here = refl
  scalarsᶠ-toScalar (column _ (val _) ∷ Δ) f (there x) = scalarsᶠ-toScalar Δ _ x
  scalarsᶠ-toScalar (column _ (objs _) ∷ Δ) f (there x) = scalarsᶠ-toScalar Δ _ x

  -- Weakening past a column that `scalars` keeps, or drops.
  scalarsᶠ-there : ∀ {n σ} Δ (f : ∀ {c} → Ref Δ c → Ref Γ c) (x : Ref (scalars Δ) c)
                 → scalarsᶠ (column n (val σ) ∷ Γ) Δ (λ y → there (f y)) x
                   ≡ there (scalarsᶠ Γ Δ f x)
  scalarsᶠ-there (column _ (val _) ∷ Δ)  f here      = refl
  scalarsᶠ-there (column _ (val _) ∷ Δ)  f (there x) = scalarsᶠ-there Δ _ x
  scalarsᶠ-there (column _ (objs _) ∷ Δ) f x         = scalarsᶠ-there Δ _ x

  scalarsᶠ-skip : ∀ {n gs} Δ (f : ∀ {c} → Ref Δ c → Ref Γ c) (x : Ref (scalars Δ) c)
                → scalarsᶠ (column n (objs gs) ∷ Γ) Δ (λ y → there (f y)) x
                  ≡ scalarsᶠ Γ Δ f x
  scalarsᶠ-skip (column _ (val _) ∷ Δ)  f here      = refl
  scalarsᶠ-skip (column _ (val _) ∷ Δ)  f (there x) = scalarsᶠ-skip Δ _ x
  scalarsᶠ-skip (column _ (objs _) ∷ Δ) f x         = scalarsᶠ-skip Δ _ x

  scalarsᶠ-id : ∀ Γ (x : Ref (scalars Γ) c) → scalarsᶠ Γ Γ (λ y → y) x ≡ x
  scalarsᶠ-id (column _ (val _) ∷ Γ) here = refl
  scalarsᶠ-id (column _ (val _) ∷ Γ) (there x) =
    trans (scalarsᶠ-there Γ (λ y → y) x) (cong there (scalarsᶠ-id Γ x))
  scalarsᶠ-id (column _ (objs _) ∷ Γ) x =
    trans (scalarsᶠ-skip Γ (λ y → y) x) (scalarsᶠ-id Γ x)

  scalarsᶠ-∘ : ∀ Θ (f : ∀ {c} → Ref Δ c → Ref Γ c) (g : ∀ {c} → Ref Θ c → Ref Δ c)
                 (x : Ref (scalars Θ) c)
             → scalarsᶠ Γ Θ (λ y → f (g y)) x ≡ scalarsᶠ Γ Δ f (scalarsᶠ Δ Θ g x)
  scalarsᶠ-∘ (column _ (val _) ∷ Θ) f g here =
    sym (scalarsᶠ-toScalar _ f (g here))
  scalarsᶠ-∘ (column _ (val _) ∷ Θ) f g (there x) = scalarsᶠ-∘ Θ f _ x
  scalarsᶠ-∘ (column _ (objs _) ∷ Θ) f g x = scalarsᶠ-∘ Θ f _ x

------------------------------------------------------------------------
-- Lifting under an object's fields, and under bound values
------------------------------------------------------------------------

-- The column map of `innerʳ`: fields stay, event scalars are renamed.
private
  innerᶠ : ∀ {Γ Δ} fs → (∀ {c} → Ref Δ c → Ref Γ c)
         → Ref (inner fs Δ) c → Ref (inner fs Γ) c
  innerᶠ {Γ = Γ} {Δ = Δ} [] f x = scalarsᶠ Γ Δ f x
  innerᶠ (_ ∷ fs) f here      = here
  innerᶠ (_ ∷ fs) f (there x) = there (innerᶠ fs f x)

  underᶠ : ∀ vs → (∀ {c} → Ref Δ c → Ref Γ c)
         → Ref (vars vs ++ˡ Δ) c → Ref (vars vs ++ˡ Γ) c
  underᶠ []       f x         = f x
  underᶠ (_ ∷ vs) f here      = here
  underᶠ (_ ∷ vs) f (there x) = there (underᶠ vs f x)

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
                → ren (innerʳ ((n , σ) ∷ fs) ρ) (there x) ≡ there (ren (innerʳ fs ρ) x)
ren-inner-there {n = n} {σ} fs ρ x =
  trans (ren-inner ((n , σ) ∷ fs) ρ (there x)) (cong there (sym (ren-inner fs ρ x)))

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
                → ren (underʳ (v ∷ vs) ρ) (there x) ≡ there (ren (underʳ vs ρ) x)
ren-under-there {v = v} vs ρ x =
  trans (ren-under (v ∷ vs) ρ (there x)) (cong there (sym (ren-under vs ρ x)))

private
  innerᶠ-cong : ∀ fs (f g : ∀ {c} → Ref Δ c → Ref Γ c)
              → (∀ {c} (x : Ref Δ c) → f x ≡ g x)
              → (x : Ref (inner fs Δ) c) → innerᶠ fs f x ≡ innerᶠ fs g x
  innerᶠ-cong []       f g p x         = scalarsᶠ-cong _ f g p x
  innerᶠ-cong (_ ∷ fs) f g p here      = refl
  innerᶠ-cong (_ ∷ fs) f g p (there x) = cong there (innerᶠ-cong fs f g p x)

  innerᶠ-id : ∀ fs (x : Ref (inner fs Γ) c) → innerᶠ fs (λ y → y) x ≡ x
  innerᶠ-id {Γ = Γ} [] x = scalarsᶠ-id Γ x
  innerᶠ-id (_ ∷ fs) here      = refl
  innerᶠ-id (_ ∷ fs) (there x) = cong there (innerᶠ-id fs x)

  innerᶠ-∘ : ∀ fs (f : ∀ {c} → Ref Δ c → Ref Γ c) (g : ∀ {c} → Ref Θ c → Ref Δ c)
               (x : Ref (inner fs Θ) c)
           → innerᶠ fs (λ y → f (g y)) x ≡ innerᶠ fs f (innerᶠ fs g x)
  innerᶠ-∘ []       f g x         = scalarsᶠ-∘ _ f g x
  innerᶠ-∘ (_ ∷ fs) f g here      = refl
  innerᶠ-∘ (_ ∷ fs) f g (there x) = cong there (innerᶠ-∘ fs f g x)

  underᶠ-cong : ∀ vs (f g : ∀ {c} → Ref Δ c → Ref Γ c)
              → (∀ {c} (x : Ref Δ c) → f x ≡ g x)
              → (x : Ref (vars vs ++ˡ Δ) c) → underᶠ vs f x ≡ underᶠ vs g x
  underᶠ-cong []       f g p x         = p x
  underᶠ-cong (_ ∷ vs) f g p here      = refl
  underᶠ-cong (_ ∷ vs) f g p (there x) = cong there (underᶠ-cong vs f g p x)

  underᶠ-id : ∀ vs (x : Ref (vars vs ++ˡ Γ) c) → underᶠ vs (λ y → y) x ≡ x
  underᶠ-id []       x         = refl
  underᶠ-id (_ ∷ vs) here      = refl
  underᶠ-id (_ ∷ vs) (there x) = cong there (underᶠ-id vs x)

  underᶠ-∘ : ∀ vs (f : ∀ {c} → Ref Δ c → Ref Γ c) (g : ∀ {c} → Ref Θ c → Ref Δ c)
               (x : Ref (vars vs ++ˡ Θ) c)
           → underᶠ vs (λ y → f (g y)) x ≡ underᶠ vs f (underᶠ vs g x)
  underᶠ-∘ []       f g x         = refl
  underᶠ-∘ (_ ∷ vs) f g here      = refl
  underᶠ-∘ (_ ∷ vs) f g (there x) = cong there (underᶠ-∘ vs f g x)

innerʳ-id : ∀ fs → innerʳ fs (idʳ {Γ}) ≡ idʳ
innerʳ-id fs = ren-ext _ _ λ x →
  trans (ren-inner fs idʳ x)
    (trans (innerᶠ-cong fs _ (λ y → y) ren-id x)
      (trans (innerᶠ-id fs x) (sym (ren-id x))))

underʳ-id : ∀ vs → underʳ vs (idʳ {Γ}) ≡ idʳ
underʳ-id vs = ren-ext _ _ λ x →
  trans (ren-under vs idʳ x)
    (trans (underᶠ-cong vs _ (λ y → y) ren-id x)
      (trans (underᶠ-id vs x) (sym (ren-id x))))

innerʳ-∘ : ∀ fs (ρ : Ren Γ Δ) (σ : Ren Δ Θ)
         → innerʳ fs (ρ ∘ʳ σ) ≡ innerʳ fs ρ ∘ʳ innerʳ fs σ
innerʳ-∘ fs ρ σ = ren-ext _ _ λ x →
  trans (ren-inner fs (ρ ∘ʳ σ) x)
    (trans (innerᶠ-cong fs _ _ (ren-∘ ρ σ) x)
      (trans (innerᶠ-∘ fs (ren ρ) (ren σ) x)
        (sym (trans (ren-∘ (innerʳ fs ρ) (innerʳ fs σ) x)
          (trans (ren-inner fs ρ _) (cong (innerᶠ fs (ren ρ)) (ren-inner fs σ x)))))))

underʳ-∘ : ∀ vs (ρ : Ren Γ Δ) (σ : Ren Δ Θ)
         → underʳ vs (ρ ∘ʳ σ) ≡ underʳ vs ρ ∘ʳ underʳ vs σ
underʳ-∘ vs ρ σ = ren-ext _ _ λ x →
  trans (ren-under vs (ρ ∘ʳ σ) x)
    (trans (underᶠ-cong vs _ _ (ren-∘ ρ σ) x)
      (trans (underᶠ-∘ vs (ren ρ) (ren σ) x)
        (sym (trans (ren-∘ (underʳ vs ρ) (underʳ vs σ) x)
          (trans (ren-under vs ρ _) (cong (underᶠ vs (ren ρ)) (ren-under vs σ x)))))))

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
  fold (ren ρ c) (renames (innerʳ fs ρ) items) start step result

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
  cong₂ (λ c′ i → fold c′ i start step result)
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
  cong₂ (λ c′ i → fold c′ i start step result)
        (ren-∘ ρ σ c)
        (trans (cong (λ τ → renames τ items) (innerʳ-∘ fs ρ σ))
               (renames-∘ (innerʳ fs ρ) (innerʳ fs σ) items))
renames-∘ ρ σ done         = refl
renames-∘ ρ σ (n ≔ e ⨾ es) = cong₂ (n ≔_⨾_) (rename-∘ ρ σ e) (renames-∘ ρ σ es)
