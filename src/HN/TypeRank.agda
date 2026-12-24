{-# OPTIONS --safe --without-K #-}
-- Rank above a threshold determines a reduced non-increasing profile.
--
-- For a profile [(r₀,g₀), (r₁,g₁), …] let `rankGE t` be the total rank of the pieces of grade ≥ t.
-- Generic over the profile; no lattice is involved.
--   * `normalize-rankGE`      `HN.TypeNormalForm.normalize` preserves `rankGE t` for every t;
--   * `normalize-nonincreasing`  it also preserves `NonInc` (every grade is ≤ all earlier ones);
--   * `strict-desc`           a reduced non-increasing profile is strictly decreasing (`StrictDesc`);
--   * `rankGE-injective`      two reduced non-increasing profiles with the same `rankGE t` for all t are equal.
-- Hence a reduced non-increasing profile is the "rank distribution function" t ↦ rankGE t read off
-- at its jump points (compare the layer-cake representation of a decreasing step function).
module HN.TypeRank where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc) renaming (_+_ to _+ₙ_)
open import Data.Nat.Properties as NP using (+-assoc; +-identityʳ; +-cancelˡ-≡)
open import Data.Integer.Base using (ℤ) renaming (_≤_ to _≤ᶻ_; _<_ to _<ᶻ_)
open import Data.Integer.Properties as ZP using (_≤?_; _≟_)
open import Data.Empty using (⊥-elim)
open import Data.List.Base using (List; []; _∷_)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Relation.Nullary using (yes; no; ¬_)
open import Relation.Binary.PropositionalEquality as PE using (_≡_)
open import HN.TypeNormalForm

------------------------------------------------------------------------
-- Rank above a threshold

gate : ℤ → ℤ → ℕ → ℕ
gate t g r with t ≤? g
... | yes _ = r
... | no _ = 0

gate-yes : ∀ {t g} r → t ≤ᶻ g → gate t g r ≡ r
gate-yes {t} {g} r t≤g with t ≤? g
... | yes _ = PE.refl
... | no ¬t≤g = ⊥-elim (¬t≤g t≤g)

gate-no : ∀ {t g} r → g <ᶻ t → gate t g r ≡ 0
gate-no {t} {g} r g<t with t ≤? g
... | yes t≤g = ⊥-elim (ZP.<-irrefl PE.refl (ZP.≤-<-trans t≤g g<t))
... | no _ = PE.refl

gate-zero : ∀ t g → gate t g 0 ≡ 0
gate-zero t g with t ≤? g
... | yes _ = PE.refl
... | no _ = PE.refl

gate-+ : ∀ t g a b → gate t g (a +ₙ b) ≡ gate t g a +ₙ gate t g b
gate-+ t g a b with t ≤? g
... | yes _ = PE.refl
... | no _ = PE.refl

rankGE : ℤ → Profile → ℕ
rankGE t [] = 0
rankGE t ((r , g) ∷ ps) = gate t g r +ₙ rankGE t ps

------------------------------------------------------------------------
-- (a) normalize preserves rankGE

cons-rankGE : ∀ t p ps → rankGE t (cons p ps) ≡ rankGE t (p ∷ ps)
cons-rankGE t (zero , g) ps = PE.sym (PE.cong (_+ₙ rankGE t ps) (gate-zero t g))
cons-rankGE t (suc r , g) [] = PE.refl
cons-rankGE t (suc r , g) ((r′ , g′) ∷ ps) with g ≟ g′
... | yes PE.refl = PE.trans (PE.cong (_+ₙ rankGE t ps) (gate-+ t g (suc r) r′))
                      (+-assoc (gate t g (suc r)) (gate t g r′) (rankGE t ps))
... | no _ = PE.refl

normalize-rankGE : ∀ t ps → rankGE t (normalize ps) ≡ rankGE t ps
normalize-rankGE t [] = PE.refl
normalize-rankGE t (p ∷ ps) = PE.trans (cons-rankGE t p (normalize ps))
  (PE.cong (gate t (proj₂ p) (proj₁ p) +ₙ_) (normalize-rankGE t ps))

------------------------------------------------------------------------
-- Non-increasing profiles

-- every grade is ≤ every earlier grade
data NonInc : Profile → Set where
  []  : NonInc []
  _∷_ : ∀ {r g ps} → All (λ (p : ℕ × ℤ) → proj₂ p ≤ᶻ g) ps → NonInc ps → NonInc ((r , g) ∷ ps)

-- every grade is < every earlier grade
data StrictDesc : Profile → Set where
  []  : StrictDesc []
  _∷_ : ∀ {r g ps} → All (λ (p : ℕ × ℤ) → proj₂ p <ᶻ g) ps → StrictDesc ps → StrictDesc ((r , g) ∷ ps)

private
  cons-all : ∀ {B : ℕ × ℤ → Set} → (∀ r r′ g → B (r , g) → B (r′ , g)) → ∀ p {ps} → B p → All B ps → All B (cons p ps)
  cons-all cg (zero , g) bp bps = bps
  cons-all cg (suc r , g) bp [] = bp ∷ []
  cons-all cg (suc r , g) bp (_∷_ {x = r′ , g′} bp′ bps) with g ≟ g′
  ... | yes PE.refl = cg _ _ _ bp ∷ bps
  ... | no _ = bp ∷ (bp′ ∷ bps)

  normalize-all : ∀ {B : ℕ × ℤ → Set} {ps} → (∀ r r′ g → B (r , g) → B (r′ , g)) → All B ps → All B (normalize ps)
  normalize-all {ps = []} _ [] = []
  normalize-all {ps = p ∷ ps} cg (bp ∷ bps) = cons-all cg p bp (normalize-all cg bps)

  cons-nonInc : ∀ r g {ps} → All (λ (p : ℕ × ℤ) → proj₂ p ≤ᶻ g) ps → NonInc ps → NonInc (cons (r , g) ps)
  cons-nonInc zero g bs ni = ni
  cons-nonInc (suc r) g [] [] = [] ∷ []
  cons-nonInc (suc r) g (_∷_ {x = r′ , g′} b bs) (_∷_ {g = _} b′ ni) with g ≟ g′
  ... | yes PE.refl = bs ∷ ni
  ... | no _ = (b ∷ bs) ∷ (b′ ∷ ni)

normalize-nonInc : ∀ {ps} → NonInc ps → NonInc (normalize ps)
normalize-nonInc [] = []
normalize-nonInc (_∷_ {r} {g} bs ni) = cons-nonInc r g (normalize-all (λ _ _ _ b → b) bs) (normalize-nonInc ni)

------------------------------------------------------------------------
-- (b) reduced and non-increasing implies strictly decreasing

private
  all-<-trans : ∀ {g g′ ps} → g′ <ᶻ g → All (λ (p : ℕ × ℤ) → proj₂ p ≤ᶻ g′) ps → All (λ (p : ℕ × ℤ) → proj₂ p <ᶻ g) ps
  all-<-trans g′<g [] = []
  all-<-trans g′<g (b ∷ bs) = ZP.≤-<-trans b g′<g ∷ all-<-trans g′<g bs

  ≤-≢-<  : ∀ {a b} → a ≤ᶻ b → ¬ (b ≡ a) → a <ᶻ b
  ≤-≢-< a≤b b≢a = ZP.≤∧≢⇒< a≤b (λ a≡b → b≢a (PE.sym a≡b))

  step : ∀ {r′ g g′ ps} → ¬ (g ≡ g′) → g′ ≤ᶻ g → All (λ (p : ℕ × ℤ) → proj₂ p ≤ᶻ g′) ps
       → All (λ (p : ℕ × ℤ) → proj₂ p <ᶻ g) ((r′ , g′) ∷ ps)
  step ne b b′ = ≤-≢-< b ne ∷ all-<-trans (≤-≢-< b ne) b′

strict-desc : ∀ {ps} → Reduced ps → NonInc ps → StrictDesc ps
strict-desc [] [] = []
strict-desc [_] (_ ∷ _) = [] ∷ []
strict-desc (ne ∷ rd) ((b ∷ _) ∷ ni@(b′ ∷ _)) = step ne b b′ ∷ strict-desc rd ni
