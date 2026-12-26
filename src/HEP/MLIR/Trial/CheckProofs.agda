{-# OPTIONS --without-K --safe #-}

-- Bridges `HEP.Backend.Check.check a ≡ []` to `HEP.MLIR.Trial.Statement.Checked a`,
-- so any analysis accepted by `HEP.MLIR.Compile.compile` satisfies the hypothesis
-- of `HEP.MLIR.Trial.Correct.update-correct`.
module HEP.MLIR.Trial.CheckProofs where

open import Data.Bool.Base using (Bool; true; false; not; _∧_; _∨_; if_then_else_; T)
open import Data.Bool.Properties using (T?)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.List.Base
  using (List; []; _∷_; _++_; map; filter; filterᵇ; deduplicate; deduplicateᵇ; length)
open import Data.List.Properties using (++-conicalˡ; ++-conicalʳ; map-++)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Membership.Propositional.Properties using (∈-++⁺ˡ; ∈-++⁺ʳ; ∈-++⁻; ∈-map⁺; ∈-map⁻)
open import Data.List.Relation.Unary.Any using (Any; here; there)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
import Data.List.Relation.Unary.AllPairs as AP
open import Data.List.Relation.Unary.Unique.Propositional using (Unique)
open import Data.Maybe.Base using (Maybe; just; nothing; is-nothing)
open import Data.Nat.Base using (ℕ; zero; suc; _+_; _<_; _≤ᵇ_; z≤n; s≤s)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂; ∃; uncurry)
open import Data.String.Base using (String)
import Data.String.Properties as StrP
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Unit.Base using (⊤; tt)
open import Relation.Binary.Definitions using (DecidableEquality)
open import Relation.Unary using (Decidable)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong; cong₂; subst)
open import Relation.Nullary.Decidable.Core using (Dec; yes; no; does; ¬?)

open import HEP.DSL.Types using (Schema; Fields; Axis; mkAxis; nBins; joinPath) renaming (here to hereʳ; there to thereʳ)
open import HEP.DSL.Analysis using (Analysis; empty; _∥_; col; mul; _≔_⨾_; done; module FreeAnalyses)
open import HEP.DSL.Expr using (Exprs)
open import HEP.DSL.Renaming using (Ren)
open import HEP.DSL.Arrow using (columnsOf)
open import HEP.DSL.Generators using (Gen; Leaf; observeᵍ; belowᵍ; withinᵍ; keepᵍ; weighᵍ; arrᵍ; eachᵍ; bindᵍ)
open import HEP.DSL.Output
  using (Cells; inOne; inBins; _×ᶜ_; Written; written; cells; sums; keeps; end; inputs
        ; Outputˢ; histᵒ; tallyᵒ; foldᵒ; Observable; Condition; histʷ; tallyʷ; asWritten)
open import HEP.DSL.Equality using (_≟ᴬ_; _≟ʷ_)
open import HEP.DSL.Dependence using (sameHist)
open import HEP.DSL.Sites using (cutSites; _≟ᵏ_)
open import HEP.Backend.Accumulation using (Kindᵒ; binsᵏ; rowᵏ; foldᵏ; kindᵒ; sameKind; Way; direct; carried; paired; way)
open import HEP.Backend.Plan using (planOf; planHists)
open import HEP.Backend.Static using (insertUniqueHist; unionHists; programHists)
open import HEP.Backend.StaticProofs
  using (MemHist; UniqueHists; uh-[]; uh-∷; unionHists-memˡ; unionHists-memʳ; unionHists-unique)
open import HEP.Backend.Check
open import HEP.Backend.CheckProofs using (unrepeated)
open import HEP.Core.Program
  using (Program; skip; _&_; onlyIf; scale; put; forObjects; define; moments; counts; histSites)
open import HEP.Core.Rename using (renameᵖ)
open import HEP.Core.Elaborate using (elaborate; elaborateAt)
open import HEP.Semantics.Bounded using (Binned)
open import HEP.Semantics.Written using (size)
open import HEP.MLIR.Trial.Lower using (Slot; Sizes; path; module Layout; module Kernel)
open import HEP.MLIR.Trial.Statement
  using (PairedForm; paired1; paired2; LeafAt; hereˡ; leftˡ; rightˡ; underˡ
        ; slotKey; Distinct; Checked)
open import HEP.MLIR.Trial.CorrectHelpers using (slot-how)

open FreeAnalyses using (leaf; act)
open Slot

------------------------------------------------------------------------
-- Small boolean / list helpers
------------------------------------------------------------------------

private
  none : ∀ {A : Set} (f : A → Problem) xs → map f xs ≡ [] → xs ≡ []
  none f [] _ = refl

  dedup : ∀ {A : Set} (_==_ : A → A → _) xs → deduplicateᵇ _==_ xs ≡ [] → xs ≡ []
  dedup _ [] _ = refl

  dedup≡ : ∀ {A : Set} (_≟_ : DecidableEquality A) xs → deduplicate _≟_ xs ≡ [] → xs ≡ []
  dedup≡ _ [] _ = refl

  dec-≡ : ∀ {A : Set} (d : Dec A) → does d ≡ true → A
  dec-≡ (yes x) _ = x

  dec-≢ : ∀ {A : Set} (d : Dec A) → does d ≡ false → A → ⊥
  dec-≢ (no ¬x) _ = ¬x

  sameHist-≡ : ∀ {a b} → sameHist a b ≡ true → a ≡ b
  sameHist-≡ {a} {b} = dec-≡ (a StrP.≟ b)

  sameHist-≢ : ∀ {a b} → sameHist a b ≡ false → a ≢ b
  sameHist-≢ {a} {b} = dec-≢ (a StrP.≟ b)

  dec-true : ∀ {A : Set} (d : Dec A) → A → does d ≡ true
  dec-true (yes _) _ = refl
  dec-true (no ¬x) x = ⊥-elim (¬x x)

  sameHist-refl : ∀ a → sameHist a a ≡ true
  sameHist-refl a = dec-true (a StrP.≟ a) refl

  ∈-filter : ∀ {A : Set} {P : A → Set} (P? : Decidable P) {xs x} → x ∈ filter P? xs → x ∈ xs × P x
  ∈-filter P? {y ∷ xs} m with P? y
  ... | yes py with m
  ...   | here refl = here refl , py
  ...   | there m′  = let a , b = ∈-filter P? m′ in there a , b
  ∈-filter P? {y ∷ xs} m | no _ = let a , b = ∈-filter P? m in there a , b

  ∈-filter⁺ : ∀ {A : Set} {P : A → Set} (P? : Decidable P) {xs x} → x ∈ xs → P x → x ∈ filter P? xs
  ∈-filter⁺ P? {y ∷ xs} (here refl) px with P? y
  ... | yes _  = here refl
  ... | no ¬py = ⊥-elim (¬py px)
  ∈-filter⁺ P? {y ∷ xs} (there m) px with P? y
  ... | yes _ = there (∈-filter⁺ P? m px)
  ... | no  _ = ∈-filter⁺ P? m px

  ∈-dedupᵇ-sub : ∀ {A : Set} {r : A → A → Bool} {xs x} → x ∈ deduplicateᵇ r xs → x ∈ xs
  ∈-dedupᵇ-sub {r = r} {y ∷ xs} (here refl) = here refl
  ∈-dedupᵇ-sub {r = r} {y ∷ xs} (there m)   = there (∈-dedupᵇ-sub (proj₁ (∈-filter (λ w → ¬? (T? (r y w))) m)))

  ∈-dedupᵇ-key : ∀ {A : Set} (key : A → String) {xs x}
               → x ∈ xs
               → ∃ λ y → y ∈ deduplicateᵇ (λ a b → sameHist (key a) (key b)) xs × key y ≡ key x
  ∈-dedupᵇ-key key {z ∷ xs} (here refl) = z , here refl , refl
  ∈-dedupᵇ-key key {z ∷ xs} {x} (there m) =
    let y , yIn , eq = ∈-dedupᵇ-key key m
    in go y (sameHist (key z) (key y)) refl yIn eq
    where
      go : ∀ y′ b → sameHist (key z) (key y′) ≡ b → y′ ∈ deduplicateᵇ (λ a c → sameHist (key a) (key c)) xs → key y′ ≡ key x
         → ∃ λ w → w ∈ deduplicateᵇ (λ a c → sameHist (key a) (key c)) (z ∷ xs) × key w ≡ key x
      go _  true  e _    eq′ = z , here refl , trans (sameHist-≡ e) eq′
      go y′ false e yIn′ eq′ =
        y′ , there (∈-filter⁺ (λ w → ¬? (T? (sameHist (key z) (key w)))) yIn′ (λ t → subst T e t)) , eq′

  UniqueBy : ∀ {A : Set} → (A → String) → List A → Set
  UniqueBy _ []       = ⊤
  UniqueBy k (x ∷ xs) = (∀ y → y ∈ xs → k x ≢ k y) × UniqueBy k xs

  filter-uniqueBy : ∀ {A : Set} (k : A → String) {P : A → Set} (P? : Decidable P) {xs}
                  → UniqueBy k xs → UniqueBy k (filter P? xs)
  filter-uniqueBy k P? {[]}     _ = tt
  filter-uniqueBy k P? {x ∷ xs} (h , u) with P? x
  ... | yes _ = (λ y m → h y (proj₁ (∈-filter P? m))) , filter-uniqueBy k P? u
  ... | no  _ = filter-uniqueBy k P? u

  dedupᵇ-uniqueBy : ∀ {A : Set} (k : A → String) (xs : List A)
                  → UniqueBy k (deduplicateᵇ (λ a b → sameHist (k a) (k b)) xs)
  dedupᵇ-uniqueBy k [] = tt
  dedupᵇ-uniqueBy k (x ∷ xs) =
    (λ y m eq → proj₂ (∈-filter (λ w → ¬? (T? (sameHist (k x) (k w)))) {xs = deduplicateᵇ (λ a b → sameHist (k a) (k b)) xs} m)
                      (subst T (sym (trans (cong (sameHist (k x)) (sym eq)) (sameHist-refl (k x)))) tt))
    , filter-uniqueBy k (λ w → ¬? (T? (sameHist (k x) (k w)))) (dedupᵇ-uniqueBy k xs)

  ∨-falseˡ : ∀ {a b} → (a ∨ b) ≡ false → a ≡ false
  ∨-falseˡ {false} _ = refl

  ∨-falseʳ : ∀ {a b} → (a ∨ b) ≡ false → b ≡ false
  ∨-falseʳ {false} p = p

  ∧-trueˡ : ∀ {a b} → (a ∧ b) ≡ true → a ≡ true
  ∧-trueˡ {true} _ = refl

  ∧-trueʳ : ∀ {a b} → (a ∧ b) ≡ true → b ≡ true
  ∧-trueʳ {true} p = p

------------------------------------------------------------------------
-- Histograms: `programHists`, `histSites`, `histClashes`, `noBins`
------------------------------------------------------------------------

private
  ∈-insertUniqueHist : ∀ {hax h′ xs} → hax ∈ insertUniqueHist h′ xs → hax ≡ h′ ⊎ hax ∈ xs
  ∈-insertUniqueHist {hax} {k , x} {[]} (here refl) = inj₁ refl
  ∈-insertUniqueHist {hax} {k , x} {(nm , y) ∷ xs} m with k StrP.≟ nm
  ... | yes refl with m
  ...   | here eq  with nBins x ≤ᵇ nBins y
  ...     | true  = inj₂ (here eq)
  ...     | false = inj₁ eq
  ∈-insertUniqueHist {hax} {k , x} {(nm , y) ∷ xs} m | yes refl | there m′ = inj₂ (there m′)
  ∈-insertUniqueHist {hax} {k , x} {(nm , y) ∷ xs} (here eq) | no _ = inj₂ (here eq)
  ∈-insertUniqueHist {hax} {k , x} {(nm , y) ∷ xs} (there m) | no _ with ∈-insertUniqueHist m
  ... | inj₁ eq = inj₁ eq
  ... | inj₂ m′ = inj₂ (there m′)

  ∈-unionHists : ∀ {hax xs ys} → hax ∈ unionHists xs ys → hax ∈ xs ⊎ hax ∈ ys
  ∈-unionHists {xs = []}     m = inj₂ m
  ∈-unionHists {xs = x ∷ xs} m with ∈-insertUniqueHist {h′ = x} m
  ... | inj₁ eq = inj₁ (here eq)
  ... | inj₂ m′   with ∈-unionHists m′
  ...   | inj₁ l = inj₁ (there l)
  ...   | inj₂ r = inj₂ r

  ∈-programHists→∈-histSites : ∀ {Γ} (p : Program Γ) {hax} → hax ∈ programHists p → hax ∈ histSites p
  ∈-programHists→∈-histSites (p₁ & p₂) m with ∈-unionHists m
  ... | inj₁ l = ∈-++⁺ˡ (∈-programHists→∈-histSites p₁ l)
  ... | inj₂ r = ∈-++⁺ʳ (histSites p₁) (∈-programHists→∈-histSites p₂ r)
  ∈-programHists→∈-histSites (onlyIf _ p)      m = ∈-programHists→∈-histSites p m
  ∈-programHists→∈-histSites (scale _ p)       m = ∈-programHists→∈-histSites p m
  ∈-programHists→∈-histSites (put moments _ _) m = m
  ∈-programHists→∈-histSites (forObjects _ _ p) m = ∈-programHists→∈-histSites p m
  ∈-programHists→∈-histSites (define _ p)      m = ∈-programHists→∈-histSites p m

  ∈-histSites→mem-programHists : ∀ {Γ} (p : Program Γ) {h ax}
                               → (h , ax) ∈ histSites p → MemHist h (programHists p)
  ∈-histSites→mem-programHists (p₁ & p₂) m with ∈-++⁻ (histSites p₁) m
  ... | inj₁ l = unionHists-memˡ (∈-histSites→mem-programHists p₁ l)
  ... | inj₂ r = unionHists-memʳ {xs = programHists p₁} (∈-histSites→mem-programHists p₂ r)
  ∈-histSites→mem-programHists (onlyIf _ p)      m = ∈-histSites→mem-programHists p m
  ∈-histSites→mem-programHists (scale _ p)       m = ∈-histSites→mem-programHists p m
  ∈-histSites→mem-programHists (put moments _ _) (here refl) = here refl
  ∈-histSites→mem-programHists (forObjects _ _ p) m = ∈-histSites→mem-programHists p m
  ∈-histSites→mem-programHists (define _ p)      m = ∈-histSites→mem-programHists p m

  memHist→∈ : ∀ {h xs} → MemHist h xs → ∃ λ ax → (h , ax) ∈ xs
  memHist→∈ {xs = (_ , ax) ∷ _} (here refl) = ax , here refl
  memHist→∈ (there m) = let ax , m′ = memHist→∈ m in ax , there m′

  programHists-unique : ∀ {Γ} (p : Program Γ) → UniqueHists (programHists p)
  programHists-unique skip              = uh-[]
  programHists-unique (p₁ & p₂)         = unionHists-unique {xs = programHists p₁} (programHists-unique p₂)
  programHists-unique (onlyIf _ p)      = programHists-unique p
  programHists-unique (scale _ p)       = programHists-unique p
  programHists-unique (put moments _ _) = uh-∷ (λ ()) uh-[]
  programHists-unique (put counts _ _)  = uh-[]
  programHists-unique (forObjects _ _ p) = programHists-unique p
  programHists-unique (define _ p)      = programHists-unique p

  histSites-renameᵖ : ∀ {Γ Δ} (r : Ren Γ Δ) (p : Program Δ)
                    → histSites (renameᵖ r p) ≡ histSites p
  histSites-renameᵖ r skip              = refl
  histSites-renameᵖ r (p₁ & p₂)         =
    trans (cong (_++ histSites (renameᵖ r p₂)) (histSites-renameᵖ r p₁))
          (cong (histSites p₁ ++_) (histSites-renameᵖ r p₂))
  histSites-renameᵖ r (onlyIf _ p)      = histSites-renameᵖ r p
  histSites-renameᵖ r (scale _ p)       = histSites-renameᵖ r p
  histSites-renameᵖ r (put moments _ _) = refl
  histSites-renameᵖ r (put counts _ _)  = refl
  histSites-renameᵖ r (forObjects _ _ p) = histSites-renameᵖ _ p
  histSites-renameᵖ r (define _ p)      = histSites-renameᵖ _ p

  leaf-in-histSites : ∀ {Γ Δ q r} h ax (es : Exprs Δ Observable) (a : Analysis Γ) n
                    → LeafAt q r (observeᵍ h (histᵒ ax) es) a
                    → (joinPath r h , ax) ∈ histSites (elaborateAt q n a)
  leaf-in-histSites h ax (_ ≔ _ ⨾ done) (leaf _) _ hereˡ = here refl
  leaf-in-histSites h ax es (a ∥ b) n (leftˡ lf)  = ∈-++⁺ˡ (leaf-in-histSites h ax es a n lf)
  leaf-in-histSites h ax es (a ∥ b) n (rightˡ lf) = ∈-++⁺ʳ (histSites (elaborateAt _ n a)) (leaf-in-histSites h ax es b _ lf)
  leaf-in-histSites h ax es (act (withinᵍ _) a) n (underˡ _ lf) = leaf-in-histSites h ax es a n lf
  leaf-in-histSites h ax es (act (keepᵍ _) a)   n (underˡ _ lf) = leaf-in-histSites h ax es a n lf
  leaf-in-histSites h ax es (act (weighᵍ _ _) a) n (underˡ _ lf) = leaf-in-histSites h ax es a n lf
  leaf-in-histSites {q = q} {r = r} h ax es (act (arrᵍ f) a) n (underˡ _ lf) =
    subst ((joinPath r h , ax) ∈_) (sym (histSites-renameᵖ (columnsOf f) (elaborateAt q n a))) (leaf-in-histSites h ax es a n lf)
  leaf-in-histSites h ax es (act (eachᵍ _ _) a) n (underˡ _ lf) = leaf-in-histSites h ax es a n lf
  leaf-in-histSites h ax es (act (bindᵍ _) a)   n (underˡ _ lf) = leaf-in-histSites h ax es a n lf

  leaf-in-cutSites : ∀ {Γ Δ q r} l (es : Exprs Δ Condition) (a : Analysis Γ)
                   → LeafAt q r (observeᵍ l tallyᵒ es) a
                   → (r , l) ∈ cutSites q a
  leaf-in-cutSites l (_ ≔ _ ⨾ done) (leaf _) hereˡ = here refl
  leaf-in-cutSites l es (a ∥ b) (leftˡ lf)  = ∈-++⁺ˡ (leaf-in-cutSites l es a lf)
  leaf-in-cutSites l es (a ∥ b) (rightˡ lf) = ∈-++⁺ʳ (cutSites _ a) (leaf-in-cutSites l es b lf)
  leaf-in-cutSites l es (act g a) (underˡ g lf) = leaf-in-cutSites l es a lf

  is-nothing-false : ∀ {A : Set} {m : Maybe A} → is-nothing m ≡ false → A
  is-nothing-false {m = just x} _ = x

  histClashWith-≡ : ∀ {h x y xs} → histClashWith (h , x) xs ≡ false → (h , y) ∈ xs → x ≡ y
  histClashWith-≡ {h} {x} {y} {(nm , z) ∷ xs} p m with h StrP.≟ nm
  ... | yes refl with m
  ...   | here eq  = trans (is-nothing-false (∨-falseˡ {is-nothing (x ≟ᴬ z)} p)) (sym (cong proj₂ eq))
  ...   | there m′ = histClashWith-≡ (∨-falseʳ {is-nothing (x ≟ᴬ z)} p) m′
  histClashWith-≡ {h} {x} {y} {(nm , z) ∷ xs} p (here eq) | no ne = ⊥-elim (ne (cong proj₁ eq))
  histClashWith-≡ {h} {x} {y} {(nm , z) ∷ xs} p (there m) | no _  = histClashWith-≡ p m

  histClashes-≡ : ∀ {xs h x y} → histClashes xs ≡ [] → (h , x) ∈ xs → (h , y) ∈ xs → x ≡ y
  histClashes-≡ {s@(k , z) ∷ xs} ok m₁ m₂ with histClashWith s xs in eq
  ... | false with m₁ | m₂
  ...   | here e₁ | here e₂ = trans (cong proj₂ e₁) (sym (cong proj₂ e₂))
  ...   | here e₁ | there m₂′ =
          trans (cong proj₂ e₁) (histClashWith-≡ eq (subst (λ k′ → (k′ , _) ∈ xs) (cong proj₁ e₁) m₂′))
  ...   | there m₁′ | here e₂ =
          sym (trans (cong proj₂ e₂) (histClashWith-≡ eq (subst (λ k′ → (k′ , _) ∈ xs) (cong proj₁ e₂) m₁′)))
  ...   | there m₁′ | there m₂′ = histClashes-≡ ok m₁′ m₂′

  noBins-pos : ∀ {xs h ax} → noBins xs ≡ [] → (h , ax) ∈ xs → 0 < nBins ax
  noBins-pos {(_ , mkAxis (suc _) _ _) ∷ _}  _  (here refl) = s≤s z≤n
  noBins-pos {(_ , mkAxis (suc _) _ _) ∷ _}  ok (there m)   = noBins-pos ok m

------------------------------------------------------------------------
-- Written outputs: `Layout.folds`, `writtenSites`, `binnedᶜ`, `writtenClashes`, `badPaired`
------------------------------------------------------------------------

private
  binnedᶜ-sound : ∀ {ys} (c : Cells ys) → binnedᶜ c ≡ true → Binned c
  binnedᶜ-sound inOne                       _ = tt
  binnedᶜ-sound (inBins (mkAxis (suc _) _ _) _) _ = s≤s z≤n
  binnedᶜ-sound (c ×ᶜ d)                    p =
    binnedᶜ-sound c (∧-trueˡ p) , binnedᶜ-sound d (∧-trueʳ p)

  emptyWritten-sound : ∀ {xs s} → emptyWritten xs ≡ [] → s ∈ xs → binnedᶜ (cells (wsOut s)) ≡ true
  emptyWritten-sound {mkWrittenSite h W ∷ xs} ok m with binnedᶜ (cells W) in eq
  ... | true with m
  ...   | here refl = eq
  ...   | there m′  = emptyWritten-sound ok m′

  writtenClashWith-≡ : ∀ {h ys₁ ys₂} {W₁ : Written ys₁} {W₂ : Written ys₂} {xs}
                     → writtenClashWith (mkWrittenSite h W₁) xs ≡ false
                     → mkWrittenSite h W₂ ∈ xs
                     → _≡_ {A = Σ Fields Written} (ys₁ , W₁) (ys₂ , W₂)
  writtenClashWith-≡ {h} {W₁ = W₁} {W₂ = W₂} {mkWrittenSite h′ W′ ∷ xs} p m with h StrP.≟ h′
  ... | yes refl with m
  ...   | here eq  = trans (is-nothing-false (∨-falseˡ {is-nothing (W₁ ≟ʷ W′)} p))
                           (sym (cong (λ s → wsFields s , wsOut s) eq))
  ...   | there m′ = writtenClashWith-≡ (∨-falseʳ {is-nothing (W₁ ≟ʷ W′)} p) m′
  writtenClashWith-≡ {h} {xs = mkWrittenSite h′ _ ∷ xs} p (here eq) | no ne = ⊥-elim (ne (cong wsPath eq))
  writtenClashWith-≡ {h} {xs = mkWrittenSite h′ _ ∷ xs} p (there m) | no _  = writtenClashWith-≡ p m

  writtenClashes-≡ : ∀ {xs h ys₁ ys₂} {W₁ : Written ys₁} {W₂ : Written ys₂}
                   → writtenClashes xs ≡ []
                   → mkWrittenSite h W₁ ∈ xs → mkWrittenSite h W₂ ∈ xs
                   → _≡_ {A = Σ Fields Written} (ys₁ , W₁) (ys₂ , W₂)
  writtenClashes-≡ {s@(mkWrittenSite k W₀) ∷ xs} ok m₁ m₂ with writtenClashWith s xs in eq
  ... | false with m₁ | m₂
  ...   | here e₁ | here e₂ =
          trans (cong (λ t → wsFields t , wsOut t) e₁) (sym (cong (λ t → wsFields t , wsOut t) e₂))
  ...   | here e₁ | there m₂′ =
          trans (cong (λ t → wsFields t , wsOut t) e₁)
                (writtenClashWith-≡ eq (subst (λ k′ → mkWrittenSite k′ _ ∈ xs) (cong wsPath e₁) m₂′))
  ...   | there m₁′ | here e₂ =
          sym (trans (cong (λ t → wsFields t , wsOut t) e₂)
                     (writtenClashWith-≡ eq (subst (λ k′ → mkWrittenSite k′ _ ∈ xs) (cong wsPath e₂) m₁′)))
  ...   | there m₁′ | there m₂′ = writtenClashes-≡ ok m₁′ m₂′

  isPairedForm-sound : ∀ {ys} (W : Written ys) → isPairedForm W ≡ true → PairedForm W
  isPairedForm-sound (written {sums = _ ∷ []} {keeps = _ ∷ _ ∷ []} _ _
                       (_ ≔ col hereʳ ⨾ _ ≔ mul (col hereʳ) (col hereʳ) ⨾ done)) _ =
    paired1 refl refl (λ _ _ → refl)
  isPairedForm-sound (written {sums = _ ∷ _ ∷ []} {keeps = _ ∷ _ ∷ _ ∷ []} _ _
                       (_ ≔ col hereʳ ⨾ _ ≔ mul (col hereʳ) (col hereʳ) ⨾ _ ≔ col (thereʳ hereʳ) ⨾ done)) _ =
    paired2 refl refl (λ _ _ _ → refl)

  badPaired-sound : ∀ {Γ} (a : Analysis Γ) {xs h ys} {W : Written ys}
                  → badPaired a xs ≡ [] → mkWrittenSite h W ∈ xs
                  → way foldᵏ h (size (cells W)) a ≡ paired
                  → PairedForm W
  badPaired-sound a {mkWrittenSite h′ W′ ∷ xs} ok m hw
    with isPairedʷ (way foldᵏ h′ (size (cells W′)) a) ∧ not (isPairedForm W′) in eq
  ... | false with m
  ...   | here refl = isPairedForm-sound W′ (not-false (subst (λ b → (isPairedʷ b ∧ not (isPairedForm W′)) ≡ false) hw eq))
    where
      not-false : ∀ {b} → not b ≡ false → b ≡ true
      not-false {true} _ = refl
  ...   | there m′ = badPaired-sound a ok m′ hw

  asSite : ∀ {Γ} {a : Analysis Γ} → Layout.Found a → WrittenSite
  asSite (Layout.found h W) = mkWrittenSite h W

  folds-sites : ∀ {Γ Δ} (a₀ : Analysis Γ) q (a : Analysis Δ)
              → map (asSite {a = a₀}) (Layout.folds a₀ q a) ≡ writtenSites q a
  folds-sites a₀ q empty = refl
  folds-sites a₀ q (a ∥ b) =
    trans (map-++ (asSite {a = a₀}) (Layout.folds a₀ q a) (Layout.folds a₀ q b))
          (trans (cong (_++ map (asSite {a = a₀}) (Layout.folds a₀ q b)) (folds-sites a₀ q a))
                 (cong (writtenSites q a ++_) (folds-sites a₀ q b)))
  folds-sites a₀ q (leaf (observeᵍ _ (histᵒ _) _)) = refl
  folds-sites a₀ q (leaf (observeᵍ _ tallyᵒ _))    = refl
  folds-sites a₀ q (leaf (observeᵍ _ (foldᵒ _) _)) = refl
  folds-sites a₀ q (act g a) = folds-sites a₀ (belowᵍ q g) a

  leaf-in-folds : ∀ {Γ Δ Δ′ q r ys} (a₀ : Analysis Γ) l (W : Written ys) (es : Exprs Δ ys) (a : Analysis Δ′)
                → LeafAt q r (observeᵍ l (foldᵒ W) es) a
                → Layout.found (joinPath r l) W ∈ Layout.folds a₀ q a
  leaf-in-folds a₀ l W es (leaf _) hereˡ = here refl
  leaf-in-folds a₀ l W es (a ∥ b) (leftˡ lf)  = ∈-++⁺ˡ (leaf-in-folds a₀ l W es a lf)
  leaf-in-folds a₀ l W es (a ∥ b) (rightˡ lf) = ∈-++⁺ʳ (Layout.folds a₀ _ a) (leaf-in-folds a₀ l W es b lf)
  leaf-in-folds a₀ l W es (act g a) (underˡ g lf) = leaf-in-folds a₀ l W es a lf

------------------------------------------------------------------------
-- Slot list membership and distinctness for `Layout.hs`, `rs`, `ws`
------------------------------------------------------------------------

module _ {Γ} (a : Analysis Γ) where
  open Kernel a

  private
    p = planOf a
    z₀ : Sizes
    z₀ = record { outs = Layout.outsᶠ a ; carries = 0 ; pairs = 0 ; counters = 0 }

    -- Membership in `hs`, `rs`, `ws`.
    ∈-hs⁻ : ∀ i xs acc {o} → o ∈ proj₂ (Layout.hs a i xs acc)
          → (∃ λ hax → hax ∈ xs × kind o ≡ binsᵏ × place o ≡ "" × label o ≡ proj₁ hax
                     × ∃ λ (e : Observable ≡ fields o) → subst Written e (histʷ (proj₂ hax)) ≡ what o)
          ⊎ o ∈ proj₂ acc
    ∈-hs⁻ i [] acc m = inj₂ m
    ∈-hs⁻ i ((n , ax) ∷ xs) acc (here refl) =
      inj₁ ((n , ax) , here refl , refl , refl , refl , refl , refl)
    ∈-hs⁻ i ((n , ax) ∷ xs) acc (there m) with ∈-hs⁻ (suc i) xs acc m
    ... | inj₁ (hax , hIn , rest) = inj₁ (hax , there hIn , rest)
    ... | inj₂ m′ = inj₂ m′

    ∈-hs⁺ : ∀ i xs acc {hax} → hax ∈ xs
          → ∃ λ o → o ∈ proj₂ (Layout.hs a i xs acc) × kind o ≡ binsᵏ × place o ≡ "" × label o ≡ proj₁ hax
                  × ∃ λ (e : Observable ≡ fields o) → subst Written e (histʷ (proj₂ hax)) ≡ what o
    ∈-hs⁺ i ((n , ax) ∷ xs) acc (here refl) =
      _ , here refl , refl , refl , refl , refl , refl
    ∈-hs⁺ i ((n , ax) ∷ xs) acc (there m) =
      let o , oIn , rest = ∈-hs⁺ (suc i) xs acc m
      in o , there oIn , rest

    ∈-rs⁻ : ∀ i cs acc {o} → o ∈ proj₂ (Layout.rs a i cs acc)
          → (∃ λ qn → qn ∈ cs × kind o ≡ rowᵏ × place o ≡ proj₁ qn × label o ≡ proj₂ qn
                    × ∃ λ (e : Condition ≡ fields o) → subst Written e tallyʷ ≡ what o)
          ⊎ o ∈ proj₂ acc
    ∈-rs⁻ i [] acc m = inj₂ m
    ∈-rs⁻ i ((q , n) ∷ cs) acc (here refl) =
      inj₁ ((q , n) , here refl , refl , refl , refl , refl , refl)
    ∈-rs⁻ i ((q , n) ∷ cs) acc (there m) with ∈-rs⁻ (suc i) cs acc m
    ... | inj₁ (qn , qIn , rest) = inj₁ (qn , there qIn , rest)
    ... | inj₂ m′ = inj₂ m′

    ∈-rs⁺ : ∀ i cs acc {qn} → qn ∈ cs
          → ∃ λ o → o ∈ proj₂ (Layout.rs a i cs acc) × kind o ≡ rowᵏ × place o ≡ proj₁ qn × label o ≡ proj₂ qn
                  × ∃ λ (e : Condition ≡ fields o) → subst Written e tallyʷ ≡ what o
    ∈-rs⁺ i ((q , n) ∷ cs) acc (here refl) =
      _ , here refl , refl , refl , refl , refl , refl
    ∈-rs⁺ i ((q , n) ∷ cs) acc (there m) =
      let o , oIn , rest = ∈-rs⁺ (suc i) cs acc m
      in o , there oIn , rest

    ∈-ws⁻ : ∀ i θ fs acc {o} → o ∈ proj₂ (Layout.ws a i θ fs acc)
          → (∃ λ f → f ∈ fs × kind o ≡ foldᵏ × place o ≡ "" × label o ≡ Layout.Found.at f
                   × ∃ λ (e : Layout.Found.fieldsᶠ f ≡ fields o) → subst Written e (Layout.Found.out f) ≡ what o)
          ⊎ o ∈ proj₂ acc
    ∈-ws⁻ i θ [] acc m = inj₂ m
    ∈-ws⁻ i θ (f@(Layout.found q W) ∷ fs) acc (here refl) =
      inj₁ (f , here refl , refl , refl , refl , refl , refl)
    ∈-ws⁻ i θ (f@(Layout.found q W) ∷ fs) acc (there m) with ∈-ws⁻ _ _ fs acc m
    ... | inj₁ (f′ , fIn , rest) = inj₁ (f′ , there fIn , rest)
    ... | inj₂ m′ = inj₂ m′

    ∈-ws⁺ : ∀ i θ fs acc {f} → f ∈ fs
          → ∃ λ o → o ∈ proj₂ (Layout.ws a i θ fs acc) × kind o ≡ foldᵏ × place o ≡ "" × label o ≡ Layout.Found.at f
                  × ∃ λ (e : Layout.Found.fieldsᶠ f ≡ fields o) → subst Written e (Layout.Found.out f) ≡ what o
    ∈-ws⁺ i θ (f@(Layout.found q W) ∷ fs) acc (here refl) =
      _ , here refl , refl , refl , refl , refl , refl
    ∈-ws⁺ i θ (f@(Layout.found q W) ∷ fs) acc (there m) =
      let o , oIn , rest = ∈-ws⁺ _ _ fs acc m
      in o , there oIn , rest

    -- Distinctness of `ws`, `rs`, `hs`.
    distinct-ws : ∀ i θ fs acc → UniqueBy Layout.Found.at fs → proj₂ acc ≡ []
                → Distinct (proj₂ (Layout.ws a i θ fs acc))
    distinct-ws i θ [] acc _ eq = subst Distinct (sym eq) tt
    distinct-ws i θ (Layout.found q W ∷ fs) acc (h , u) eq =
      (λ o′ m′ ke → go m′ ke) , distinct-ws _ _ fs acc u eq
      where
        go : ∀ {o′} → o′ ∈ proj₂ (Layout.ws a _ _ fs acc) → (foldᵏ , "" , q) ≡ slotKey o′ → ⊥
        go m′ ke with ∈-ws⁻ _ _ fs acc m′
        ... | inj₁ (f′ , fIn , _ , _ , el , _) =
              h f′ fIn (trans (cong (λ t → proj₂ (proj₂ t)) ke) el)
        ... | inj₂ mAcc = aux (subst (_ ∈_) eq mAcc)
          where
            aux : ∀ {x} → x ∈ [] → ⊥
            aux ()

    distinct-rs : ∀ i cs acc → Unique cs
                → (∀ o → o ∈ proj₂ acc → kind o ≡ foldᵏ)
                → Distinct (proj₂ acc)
                → Distinct (proj₂ (Layout.rs a i cs acc))
    distinct-rs i [] acc _ _ dAcc = dAcc
    distinct-rs i ((q , n) ∷ cs) acc (h AP.∷ u) onlyF dAcc =
      (λ o′ m′ ke → go m′ ke) , distinct-rs (suc i) cs acc u onlyF dAcc
      where
        go : ∀ {o′} → o′ ∈ proj₂ (Layout.rs a (suc i) cs acc) → (rowᵏ , q , n) ≡ slotKey o′ → ⊥
        go m′ ke with ∈-rs⁻ (suc i) cs acc m′
        ... | inj₁ (qn′ , qIn , _ , ep , el , _) =
              all-not h qIn (cong₂ _,_ (trans (cong (λ t → proj₁ (proj₂ t)) ke) ep)
                                       (trans (cong (λ t → proj₂ (proj₂ t)) ke) el))
          where
            all-not : ∀ {A : Set} {x : A} {ys} → All (λ y → x ≢ y) ys → ∀ {y} → y ∈ ys → x ≡ y → ⊥
            all-not (p ∷ _)  (here refl) eq = p eq
            all-not (_ ∷ ps) (there m)   eq = all-not ps m eq
        ... | inj₂ mAcc = aux (trans (cong proj₁ ke) (onlyF _ mAcc))
          where
            aux : rowᵏ ≡ foldᵏ → ⊥
            aux ()

    distinct-hs : ∀ i xs acc → UniqueHists xs
                → (∀ o → o ∈ proj₂ acc → kind o ≢ binsᵏ)
                → Distinct (proj₂ acc)
                → Distinct (proj₂ (Layout.hs a i xs acc))
    distinct-hs i [] acc _ _ dAcc = dAcc
    distinct-hs i ((n , ax) ∷ xs) acc (uh-∷ ¬mem u) notB dAcc =
      (λ o′ m′ ke → go m′ ke) , distinct-hs (suc i) xs acc u notB dAcc
      where
        go : ∀ {o′} → o′ ∈ proj₂ (Layout.hs a (suc i) xs acc) → (binsᵏ , "" , n) ≡ slotKey o′ → ⊥
        go m′ ke with ∈-hs⁻ (suc i) xs acc m′
        ... | inj₁ (hax , hIn , _ , _ , el , _) =
              ¬mem (in→mem hIn (trans (cong (λ t → proj₂ (proj₂ t)) ke) el))
          where
            in→mem : ∀ {y ys} → y ∈ ys → n ≡ proj₁ y → MemHist n ys
            in→mem (here refl) eq = here eq
            in→mem (there m)   eq = there (in→mem m eq)
        ... | inj₂ mAcc = notB _ mAcc (sym (cong proj₁ ke))

------------------------------------------------------------------------
-- Main theorem: `check a ≡ [] → Checked a`
------------------------------------------------------------------------

  check-to-checked : check a ≡ [] → Checked a
  check-to-checked ok = record
    { binned   = binnedAll
    ; distinct = distinctAll
    ; leavesOk = leavesAll
    ; pairedOk = pairedAll
    }
    where
      rest₁ = ++-conicalʳ (schemaProblems Γ) _ ok
      rest₂ = ++-conicalʳ (labelProblems a) _ rest₁
      rest₃ = ++-conicalʳ (sfProblems a) _ rest₂
      hClash0 : histClashes (histSites (elaborate a)) ≡ []
      hClash0 = dedup _ _ (none histogramClash _ (++-conicalˡ (clashProblems a) _ rest₃))
      rest₄ = ++-conicalʳ (clashProblems a) _ rest₃
      axes0 = dedup _ _ (none emptyAxis _ (++-conicalˡ (axisProblems a) _ rest₄))
      noBins0 : noBins (histSites (elaborate a)) ≡ []
      noBins0 = ++-conicalˡ (noBins (histSites (elaborate a))) _ axes0
      emptyW0 : emptyWritten (writtenSites "" a) ≡ []
      emptyW0 = ++-conicalʳ (noBins (histSites (elaborate a))) _ axes0
      rest₅ = ++-conicalʳ (axisProblems a) _ rest₄
      uRows : Unique (cutSites "" a)
      uRows = unrepeated _≟ᵏ_ _ (dedup≡ _ _ (none (uncurry repeatedRow) _ (++-conicalˡ (rowProblems a) _ rest₅)))
      rest₆ = ++-conicalʳ (rowProblems a) _ rest₅
      wClash0 : writtenClashes (writtenSites "" a) ≡ []
      wClash0 = dedup _ _ (none writtenClash _ (++-conicalˡ (writtenClashProblems a) _ rest₆))
      badP0 : badPaired a (writtenSites "" a) ≡ []
      badP0 = dedup _ _ (none unsupportedPaired _ (++-conicalʳ (writtenClashProblems a) _ rest₆))

      wsAcc = Layout.ws a 0 0 (Layout.written′ a) (z₀ , [])
      rsAcc = Layout.rs a 0 (cutSites "" a) wsAcc

      ws-onlyF : ∀ o → o ∈ proj₂ wsAcc → kind o ≡ foldᵏ
      ws-onlyF o m with ∈-ws⁻ 0 0 (Layout.written′ a) (z₀ , []) m
      ... | inj₁ (_ , _ , ek , _) = ek
      ... | inj₂ ()

      rs-notB : ∀ o → o ∈ proj₂ rsAcc → kind o ≢ binsᵏ
      rs-notB o m eq with ∈-rs⁻ 0 (cutSites "" a) wsAcc m
      ... | inj₁ (_ , _ , ek , _) = aux (trans (sym ek) eq)
        where
          aux : rowᵏ ≡ binsᵏ → ⊥
          aux ()
      ... | inj₂ mW = aux (trans (sym (ws-onlyF o mW)) eq)
        where
          aux : foldᵏ ≡ binsᵏ → ⊥
          aux ()

      distinctAll : Distinct allSlots
      distinctAll =
        distinct-hs 0 (planHists p) rsAcc (programHists-unique (elaborate a)) rs-notB
          (distinct-rs 0 (cutSites "" a) wsAcc uRows ws-onlyF
            (distinct-ws 0 0 (Layout.written′ a) (z₀ , []) (dedupᵇ-uniqueBy Layout.Found.at (Layout.folds a "" a)) refl))

      binnedAll : ∀ {o} → o ∈ allSlots → Binned (cells (what o))
      binnedAll {o} m with ∈-hs⁻ 0 (planHists p) rsAcc m
      ... | inj₁ ((h , ax) , hIn , _ , _ , _ , refl , eW) =
            subst (λ W → Binned (cells W)) eW
                  (noBins-pos noBins0 (∈-programHists→∈-histSites (elaborate a) hIn))
      ... | inj₂ mR with ∈-rs⁻ 0 (cutSites "" a) wsAcc mR
      ...   | inj₁ (_ , _ , _ , _ , _ , refl , eW) = subst (λ W → Binned (cells W)) eW tt
      ...   | inj₂ mW with ∈-ws⁻ 0 0 (Layout.written′ a) (z₀ , []) mW
      ...     | inj₁ (f@(Layout.found q W) , fIn , _ , _ , _ , refl , eW) =
                let sIn = subst (mkWrittenSite q W ∈_) (folds-sites a "" a)
                                (∈-map⁺ (asSite {a = a}) (∈-dedupᵇ-sub fIn))
                in subst (λ W′ → Binned (cells W′)) eW (binnedᶜ-sound (cells W) (emptyWritten-sound emptyW0 sIn))
      ...     | inj₂ ()

      leavesAll : ∀ {Δ q ys} (l : String) (o : Outputˢ ys) (es : Exprs Δ ys)
                → LeafAt "" q (observeᵍ l o es) a
                → ∃ λ s → s ∈ allSlots
                        × kind s ≡ kindᵒ o
                        × place s ≡ (if sameKind (kindᵒ o) rowᵏ then q else "")
                        × label s ≡ (if sameKind (kindᵒ o) rowᵏ then l else joinPath q l)
                        × ∃ λ (e : ys ≡ fields s) → subst Written e (asWritten o) ≡ what s
      leavesAll {q = q} l (histᵒ ax) es lf =
        let hInS = leaf-in-histSites l ax es a 0 lf
            ax′ , hInP = memHist→∈ (∈-histSites→mem-programHists (elaborate a) hInS)
            axEq : ax ≡ ax′
            axEq = histClashes-≡ hClash0 hInS (∈-programHists→∈-histSites (elaborate a) hInP)
            s , sIn , ek , ep , el , eF , eW = ∈-hs⁺ 0 (planHists p) rsAcc hInP
        in s , sIn , ek , ep , el , eF , trans (cong (λ x → subst Written eF (histʷ x)) axEq) eW
      leavesAll {q = q} l tallyᵒ es lf =
        let cIn = leaf-in-cutSites l es a lf
            s , sIn , ek , ep , el , eF , eW = ∈-rs⁺ 0 (cutSites "" a) wsAcc cIn
        in s , ∈-hs-acc 0 (planHists p) rsAcc sIn , ek , ep , el , eF , eW
        where
          ∈-hs-acc : ∀ i xs acc {x} → x ∈ proj₂ acc → x ∈ proj₂ (Layout.hs a i xs acc)
          ∈-hs-acc i []       acc m = m
          ∈-hs-acc i (_ ∷ xs) acc m = there (∈-hs-acc (suc i) xs acc m)
      leavesAll {q = q} {ys} l (foldᵒ W) es lf =
        let fInF = leaf-in-folds a l W es a lf
            f′@(Layout.found h′ W′) , f′In , eqH = ∈-dedupᵇ-key Layout.Found.at fInF
            sIn1 = subst (mkWrittenSite (joinPath q l) W ∈_) (folds-sites a "" a)
                         (∈-map⁺ (asSite {a = a}) fInF)
            sIn2 = subst (λ h → mkWrittenSite h W′ ∈ writtenSites "" a) eqH
                         (subst (mkWrittenSite h′ W′ ∈_) (folds-sites a "" a)
                                (∈-map⁺ (asSite {a = a}) (∈-dedupᵇ-sub f′In)))
            wEq = writtenClashes-≡ wClash0 sIn1 sIn2
            s , sIn , ek , ep , el , eF , eW = ∈-ws⁺ 0 0 (Layout.written′ a) (z₀ , []) f′In
            sInAll = ∈-hs-acc 0 (planHists p) rsAcc (∈-rs-acc 0 (cutSites "" a) wsAcc sIn)
            eTot : ∃ λ (e : ys ≡ fields s) → subst Written e W ≡ what s
            eTot = combine wEq eF eW
        in s , sInAll , ek , ep , trans el eqH , eTot
        where
          ∈-hs-acc : ∀ i xs acc {x} → x ∈ proj₂ acc → x ∈ proj₂ (Layout.hs a i xs acc)
          ∈-hs-acc i []       acc m = m
          ∈-hs-acc i (_ ∷ xs) acc m = there (∈-hs-acc (suc i) xs acc m)

          ∈-rs-acc : ∀ i xs acc {x} → x ∈ proj₂ acc → x ∈ proj₂ (Layout.rs a i xs acc)
          ∈-rs-acc i []       acc m = m
          ∈-rs-acc i (_ ∷ xs) acc m = there (∈-rs-acc (suc i) xs acc m)

          combine : ∀ {ys₁ ys₂ ys₃} {W₁ : Written ys₁} {W₂ : Written ys₂} {W₃ : Written ys₃}
                  → _≡_ {A = Σ Fields Written} (ys₁ , W₁) (ys₂ , W₂)
                  → (e₂ : ys₂ ≡ ys₃) → subst Written e₂ W₂ ≡ W₃
                  → ∃ λ (e : ys₁ ≡ ys₃) → subst Written e W₁ ≡ W₃
          combine refl e₂ eW = e₂ , eW

      pairedAll : ∀ {o} → o ∈ allSlots → how o ≡ paired → PairedForm (what o)
      pairedAll {o} m hp with ∈-hs⁻ 0 (planHists p) rsAcc m
      ... | inj₁ ((_ , ax) , _ , _ , _ , _ , refl , eW) =
            subst PairedForm eW (paired2 refl refl (λ _ _ _ → refl))
      ... | inj₂ mR with ∈-rs⁻ 0 (cutSites "" a) wsAcc mR
      ...   | inj₁ (_ , _ , ek , _ , _ , refl , eW) =
              ⊥-elim (not-paired-1 (trans (sym (slot-how a m)) hp) ek eW)
        where
          not-paired-1 : way (kind o) (path o) (size (cells (what o))) a ≡ paired
                       → kind o ≡ rowᵏ → tallyʷ ≡ what o → ⊥
          not-paired-1 wp _ refl with way-row-1 wp
            where
              way-row-1 : ∀ {k l} → way k l 1 a ≡ paired → ⊥
              way-row-1 q = aux _ q
                where
                  aux : ∀ b → (if b then direct else carried) ≡ paired → ⊥
                  aux true  ()
                  aux false ()
          ... | ()
      ...   | inj₂ mW with ∈-ws⁻ 0 0 (Layout.written′ a) (z₀ , []) mW
      ...     | inj₁ (Layout.found q W , fIn , ek , ep , el , refl , eW) =
                let sIn = subst (mkWrittenSite q W ∈_) (folds-sites a "" a)
                                (∈-map⁺ (asSite {a = a}) (∈-dedupᵇ-sub fIn))
                    pathEq : path o ≡ q
                    pathEq = trans (cong (λ x → joinPath x (label o)) ep) el
                    wEq : way foldᵏ q (size (cells W)) a ≡ paired
                    wEq = subst (λ k → way k q (size (cells W)) a ≡ paired) ek
                            (subst (λ l → way (kind o) l (size (cells W)) a ≡ paired) pathEq
                              (subst (λ W′ → way (kind o) (path o) (size (cells W′)) a ≡ paired) (sym eW)
                                (trans (sym (slot-how a m)) hp)))
                in subst PairedForm eW (badPaired-sound a badP0 sIn wEq)
      ...     | inj₂ ()
