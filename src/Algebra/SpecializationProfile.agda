{-# OPTIONS --safe --without-K #-}
-- Specialization profiles of a polynomial matrix.
--
-- For an m × n matrix A over K[t] let D be its Smith form (`Algebra.PolynomialEuclidean.smith`), with nonzero pivots
-- d₀ ∥ d₁ ∥ … ∥ d_{R−1}. The profile of A consists of
--   * R = `rk`, the number of nonzero pivots;
--   * σ i = `σ`, the t-adic order of the pivot dᵢ (`Algebra.UniformizerValuationPolynomial`), nondecreasing;
--   * δ j = `δ`, the sum σ 0 + … + σ (j−1) (`δ-snoc`: δ (j+1) = δ j + σ j).
-- Orders are valuations of K[t]-invariant factors; units of K[[t]] do not change them, so nothing here uses power series.
--
-- Results, for arbitrary shapes (zero, rectangular, empty):
--   * `σ-mono`: σ i ≤ σ (i+1) while both pivots are nonzero;
--   * `minors-vanish`, `minors-not-vanish`: every (R+1)-minor of A is 0 and some R-minor is not, so R is the
--     determinantal rank of A over K[t] (`RankIs`);
--   * `minor-order`: t^{δ j} divides every j-minor of A, for j ≤ R;
--   * `minor-order-sharp`: no t^{δ j + 1} divides every j-minor.
-- The specialization at t = 0 is in `Algebra.SpecializationProfile.Evaluation`, degree bounds in
-- `Algebra.SpecializationProfile.DegreeBudget`.
-- The proofs apply `Algebra.SmithDivisors.Divisors.divides` and `greatest` at the uniformizer t, with
-- `Algebra.SmithLocalExponents.valuation-product`; the uniqueness of invariant factors is not reproved.
-- "Some minor is nonzero" is stated as "not every minor vanishes"; a witness needs a search over index functions.
-- Reference: S. Lang, Algebra, rev. 3rd ed., GTM 211, Ch. III §7 and Ch. XIII §4;
--   F. R. Gantmacher, The Theory of Matrices, Vol. 1, Ch. VI §3 (determinantal divisors).
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
open import Relation.Binary.Definitions using (DecidableEquality)
module Algebra.SpecializationProfile {A : Set}
  {_⊕_ _⊗_ : A → A → A} {⊖_ : A → A} {𝟘 𝟙 : A}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (_≟_ : DecidableEquality A)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (1≢0 : 𝟙 ≢ 𝟘)
  where

open import Algebra.Bundles using (CommutativeRing)
open import Algebra.Polynomial.Base isField using (Poly; polyRing; _≈ₚ_)
open import Algebra.UniformizerValuationPolynomial isField _≟_ inverse 1≢0 using (X-uniformizer)
open import Algebra.UniformizerValuation polyRing using (Uniformizer; valuation; πpow; divides⇒≤; ≤⇒divides)
open import Algebra.SmithLocalExponents polyRing using (vsum; product-nz; valuation-product; exponent-assoc; factor-chain)
open import Algebra.SmithDivisors polyRing using (factor; prefix; product; Divides; module Divisors)
import Algebra.SmithShape polyRing as S
open S using (_∥_; Smith; Result)
open import Matrix.Base (CommutativeRing.semiring polyRing) using (Matrix)
open import Matrix.Determinant polyRing using (det)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _+_; _≤_; _<_; s≤s; z≤n)
import Data.Nat.Properties as ℕP
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Data.Empty using (⊥-elim; ⊥)
open import Relation.Nullary using (¬_)
import Relation.Binary.PropositionalEquality as P

open CommutativeRing polyRing using (_≈_; 0#; 1#; _*_; zeroˡ; zeroʳ; sym; trans; refl; *-congʳ; *-congˡ; *-identityʳ)

T : Uniformizer
T = X-uniformizer

private
  variable m n : ℕ

------------------------------------------------------------------------
-- Rank, orders and their partial sums, by recursion on the Smith form.

-- The number of nonzero pivots.
rk : ∀ {m n} {B : Matrix m n} → Smith B → ℕ
rk (S.no-rows _) = 0
rk (S.no-cols _) = 0
rk (S.zeros _ _) = 0
rk (S.pivot _ _ _ _ _ s) = suc (rk s)

-- The t-order of the i-th pivot (0 beyond the rank).
σ : ∀ {m n} {B : Matrix m n} → Smith B → ℕ → ℕ
σ (S.pivot d _ nz _ _ _) zero = valuation T d nz
σ (S.pivot _ _ _ _ _ s) (suc i) = σ s i
σ (S.no-rows _) _ = 0
σ (S.no-cols _) _ = 0
σ (S.zeros _ _) _ = 0

-- δ j = σ 0 + … + σ (j−1), summed from the front (the shape of `vsum`).
δ : ∀ {m n} {B : Matrix m n} → Smith B → ℕ → ℕ
δ (S.pivot _ _ _ _ _ _) zero = 0
δ (S.pivot d _ nz _ _ s) (suc j) = valuation T d nz + δ s j
δ (S.no-rows _) _ = 0
δ (S.no-cols _) _ = 0
δ (S.zeros _ _) _ = 0

δ-zero : ∀ {m n} {B : Matrix m n} (s : Smith B) → δ s 0 P.≡ 0
δ-zero (S.pivot _ _ _ _ _ _) = P.refl
δ-zero (S.no-rows _) = P.refl
δ-zero (S.no-cols _) = P.refl
δ-zero (S.zeros _ _) = P.refl

-- The same sum extended on the right: σ j + δ j = δ (j + 1).
δ-snoc : ∀ {m n} {B : Matrix m n} (s : Smith B) j → δ s (suc j) P.≡ δ s j + σ s j
δ-snoc (S.pivot d _ nz _ _ s) zero = P.trans (P.cong (valuation T d nz +_) (δ-zero s)) (ℕP.+-comm _ 0)
δ-snoc (S.pivot d _ nz _ _ s) (suc j) = P.trans (P.cong (valuation T d nz +_) (δ-snoc s j)) (P.sym (ℕP.+-assoc (valuation T d nz) (δ s j) (σ s j)))
δ-snoc (S.no-rows _) _ = P.refl
δ-snoc (S.no-cols _) _ = P.refl
δ-snoc (S.zeros _ _) _ = P.refl

------------------------------------------------------------------------
-- Pivots below the rank are nonzero, pivots from the rank on are zero.

factor-nz : ∀ {m n} {B : Matrix m n} (s : Smith B) i → i < rk s → ¬ (factor s i ≈ 0#)
factor-nz (S.pivot d _ nz _ _ _) zero _ = nz
factor-nz (S.pivot _ _ _ _ _ s) (suc i) (s≤s lt) = factor-nz s i lt
factor-nz (S.no-rows _) _ ()
factor-nz (S.no-cols _) _ ()
factor-nz (S.zeros _ _) _ ()

rk≤rows : ∀ {m n} {B : Matrix m n} (s : Smith B) → rk s ≤ m
rk≤rows (S.no-rows _) = z≤n
rk≤rows (S.no-cols _) = z≤n
rk≤rows (S.zeros _ _) = z≤n
rk≤rows (S.pivot _ _ _ _ _ s) = s≤s (rk≤rows s)

rk≤cols : ∀ {m n} {B : Matrix m n} (s : Smith B) → rk s ≤ n
rk≤cols (S.no-rows _) = z≤n
rk≤cols (S.no-cols _) = z≤n
rk≤cols (S.zeros _ _) = z≤n
rk≤cols (S.pivot _ _ _ _ _ s) = s≤s (rk≤cols s)

-- The product of the first R + 1 pivots is zero.
prefix-rk : ∀ {m n} {B : Matrix m n} (s : Smith B) → prefix s (suc (rk s)) ≈ 0#
prefix-rk (S.pivot d _ _ _ _ s) = trans (*-congˡ {d} {prefix s (suc (rk s))} {0#} (prefix-rk s)) (zeroʳ d)
prefix-rk (S.no-rows _) = zeroˡ 1#
prefix-rk (S.no-cols _) = zeroˡ 1#
prefix-rk (S.zeros _ _) = zeroˡ 1#

------------------------------------------------------------------------
-- The orders are the valuations of the pivots, and are nondecreasing.

valuation-irrel : ∀ x (p q : ¬ (x ≈ 0#)) → valuation T x p P.≡ valuation T x q
valuation-irrel x p q = ℕP.≤-antisym
  (proj₁≤ p q) (proj₁≤ q p)
  where
  open import Algebra.UniformizerValuation polyRing using (valuation-dvd)
  proj₁≤ : ∀ (p q : ¬ (x ≈ 0#)) → valuation T x p ≤ valuation T x q
  proj₁≤ p q = valuation-dvd T x x p q S.∥-refl

σ-valuation : ∀ {m n} {B : Matrix m n} (s : Smith B) i (lt : i < rk s) →
  σ s i P.≡ valuation T (factor s i) (factor-nz s i lt)
σ-valuation (S.pivot d _ nz _ _ _) zero _ = P.refl
σ-valuation (S.pivot _ _ _ _ _ s) (suc i) (s≤s lt) = σ-valuation s i lt
σ-valuation (S.no-rows _) _ ()
σ-valuation (S.no-cols _) _ ()
σ-valuation (S.zeros _ _) _ ()

-- σ i ≤ σ (i + 1) whenever the second pivot is nonzero.
σ-mono : ∀ {m n} {B : Matrix m n} (s : Smith B) i → suc i < rk s → σ s i ≤ σ s (suc i)
σ-mono s i lt = P.subst₂ _≤_ (P.sym (σ-valuation s i (ℕP.<-trans ℕP.≤-refl lt))) (P.sym (σ-valuation s (suc i) lt))
  (valuation-dvd′ s i (ℕP.<-trans ℕP.≤-refl lt) lt)
  where
  open import Algebra.SmithLocalExponents polyRing using (exponent-monotone)
  valuation-dvd′ : ∀ {m n} {B : Matrix m n} (s : Smith B) i (l0 : i < rk s) (l1 : suc i < rk s) →
    valuation T (factor s i) (factor-nz s i l0) ≤ valuation T (factor s (suc i)) (factor-nz s (suc i) l1)
  valuation-dvd′ s i l0 l1 = exponent-monotone T s i (factor-nz s i l0) (factor-nz s (suc i) l1)

-- δ j is the valuation of the product of the first j pivots.
δ-vsum : ∀ {m n} {B : Matrix m n} (s : Smith B) j (le : j ≤ rk s) →
  vsum T (factor s) j (λ i lt → factor-nz s i (ℕP.<-≤-trans lt le)) P.≡ δ s j
δ-vsum (S.pivot d _ nz _ _ s) (suc j) (s≤s le) = P.cong (valuation T d nz +_) (δ-vsum s j le)
δ-vsum (S.pivot _ _ _ _ _ _) zero le = P.refl
δ-vsum (S.no-rows _) zero le = P.refl
δ-vsum (S.no-cols _) zero le = P.refl
δ-vsum (S.zeros _ _) zero le = P.refl
δ-vsum (S.no-rows _) (suc j) ()
δ-vsum (S.no-cols _) (suc j) ()
δ-vsum (S.zeros _ _) (suc j) ()

δ-prefix : ∀ {m n} {B : Matrix m n} (s : Smith B) j (le : j ≤ rk s) →
  valuation T (prefix s j) (product-nz T (factor s) j (λ i lt → factor-nz s i (ℕP.<-≤-trans lt le))) P.≡ δ s j
δ-prefix s j le = P.trans (valuation-product T (factor s) j _) (δ-vsum s j le)

------------------------------------------------------------------------
-- Minors.

-- All k-minors of M vanish.
Vanishes : ∀ {m n} → Matrix m n → ℕ → Set _
Vanishes {m} {n} M k = ∀ (i : Fin k → Fin m) (j : Fin k → Fin n) → det (λ a b → M (i a) (j b)) ≈ 0#

-- A multiple of 0 is 0.
zero-∥ : ∀ {p x} → p ≈ 0# → p ∥ x → x ≈ 0#
zero-∥ {p} {x} p≈0 (y , e) = trans e (trans (*-congʳ {y} p≈0) (zeroˡ y))

-- r is the determinantal rank: some r-minor is nonzero and every (r+1)-minor is zero.
RankIs : ∀ {m n} → Matrix m n → ℕ → Set _
RankIs M r = ¬ Vanishes M r × Vanishes M (suc r)

module _ {A : Matrix m n} (r : Result A) where
  private
    nrm = Result.normal r
    rows≥ = rk≤rows nrm
    cols≥ = rk≤cols nrm

  -- The profile of A: rank, orders, partial sums.
  R : ℕ
  R = rk nrm

  ord : ℕ → ℕ
  ord = σ nrm

  δ′ : ℕ → ℕ
  δ′ = δ nrm

  -- Every (R+1)-minor of A is zero: prefix (R+1) = 0 divides it.
  minors-vanish : Vanishes A (suc R)
  minors-vanish i j = zero-∥ (prefix-rk nrm) (Divisors.divides r (suc R) i j)

  -- Some R-minor of A is nonzero: otherwise 0 would divide prefix R, which is nonzero.
  minors-not-vanish : ¬ Vanishes A R
  minors-not-vanish h = product-nz T (factor nrm) R (λ i lt → factor-nz nrm i lt)
    (zero-∥ {0#} (refl) (Divisors.greatest r rows≥ cols≥ 0# (λ i j → 0# , trans (h i j) (sym (zeroʳ 0#)))))

  rank-is : RankIs A R
  rank-is = minors-not-vanish , minors-vanish

  -- t^{δ j} divides every j-minor of A (j ≤ R).
  minor-order : ∀ j (le : j ≤ R) (i : Fin j → Fin m) (k : Fin j → Fin n) → πpow T (δ nrm j) ∥ det (λ a b → A (i a) (k b))
  minor-order j le i k = S.∥-trans {prefix nrm j} {det (λ a b → A (i a) (k b))} {πpow T (δ nrm j)} pow-prefix (Divisors.divides r j i k)
    where
    nz = λ l lt → factor-nz nrm l (ℕP.<-≤-trans lt le)
    pnz = product-nz T (factor nrm) j nz
    pow-prefix : πpow T (δ nrm j) ∥ prefix nrm j
    pow-prefix = P.subst (λ e → πpow T e ∥ prefix nrm j) (δ-prefix nrm j le) (≤⇒divides T (prefix nrm j) pnz _ ℕP.≤-refl)

  -- No higher power t^{δ j + 1} divides every j-minor.
  minor-order-sharp : ∀ j (le : j ≤ R) → ¬ Divides A j (πpow T (suc (δ nrm j)))
  minor-order-sharp j le h = ℕP.1+n≰n (P.subst (suc (δ nrm j) ≤_) (δ-prefix nrm j le)
    (divides⇒≤ T (prefix nrm j) (product-nz T (factor nrm) j (λ l lt → factor-nz nrm l (ℕP.<-≤-trans lt le))) (suc (δ nrm j))
      (Divisors.greatest r (ℕP.≤-trans le rows≥) (ℕP.≤-trans le cols≥) (πpow T (suc (δ nrm j))) h)))
