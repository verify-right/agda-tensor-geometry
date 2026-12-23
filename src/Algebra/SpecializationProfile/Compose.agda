{-# OPTIONS --safe --without-K #-}
-- The profile is an invariant of the equivalence class of a polynomial matrix.
--
-- Two Smith forms of one matrix have the same rank R and the same sums δ j (`R-unique`, `δ-unique`), hence the same
-- orders σ. Equivalent matrices (U·A·V = B with U, V invertible over K[t]) have equal profiles (`R-invariant`,
-- `δ-invariant`): a Smith form of B is also a Smith form of A, by composing the equivalences.
-- The determinantal divisors of A and B coincide (`Algebra.MinorMonotone.equivalent`); the proofs use the associate
-- prefix products of `Algebra.SmithDivisors.associate` and `Algebra.SmithLocalExponents.exponent-sum-unique`.
-- Not proved here: the profile of A ⊕ B and A ⊗ B (sorted merge, sums of orders). They reduce to the profile of a
-- diagonal matrix that is not in chain order, which needs minors of diagonal matrices and a sorting permutation of the
-- diagonal; see the notes of the batch.
-- Reference: S. Lang, Algebra, rev. 3rd ed., Ch. III §7; F. R. Gantmacher, The Theory of Matrices, Vol. 1, Ch. VI §3.
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
open import Relation.Binary.Definitions using (DecidableEquality)
module Algebra.SpecializationProfile.Compose {A : Set}
  {_⊕_ _⊗_ : A → A → A} {⊖_ : A → A} {𝟘 𝟙 : A}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (_≟_ : DecidableEquality A)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (1≢0 : 𝟙 ≢ 𝟘)
  where

open import Algebra.Bundles using (CommutativeRing)
open import Algebra.Polynomial.Base isField using (polyRing)
open import Algebra.SpecializationProfile isField _≟_ inverse 1≢0
open import Algebra.SmithDivisors polyRing using (factor; prefix; associate)
open import Algebra.SmithLocalExponents polyRing using (product-nz; exponent-sum-unique)
import Algebra.SmithShape polyRing as S
open S using (Smith; Result)
open import Matrix.Base (CommutativeRing.semiring polyRing) using (Matrix)
open import Matrix.Equivalence polyRing using (Equivalent; eq-trans)
open import Data.Nat.Base as ℕ using (ℕ; suc; _≤_; _<_)
import Data.Nat.Properties as ℕP
open import Data.Product.Base using (_,_; proj₁; proj₂)
open import Relation.Nullary using (¬_)
import Relation.Binary.PropositionalEquality as P

private
  module Pl = CommutativeRing polyRing

module _ {m n} {M : Matrix m n} (r r′ : Result M) where
  private
    nrm = Result.normal r
    nrm′ = Result.normal r′

  -- A Smith form with fewer pivots would make the product of its first R′ + 1 pivots zero. The two prefix products are
  -- associate, so the other product is zero too, but it is a product of R′ + 1 ≤ R nonzero pivots.
  R≤ : R r ≤ R r′
  R≤ = ℕP.≮⇒≥ λ lt → product-nz T (factor nrm) (suc (R r′)) (λ i l → factor-nz nrm i (ℕP.<-≤-trans l lt))
    (zero-∥ {prefix nrm′ (suc (R r′))} (prefix-rk nrm′)
      (proj₂ (associate r r′ (suc (R r′)) (ℕP.≤-trans lt (rk≤rows nrm)) (ℕP.≤-trans lt (rk≤cols nrm)))))

R-unique : ∀ {m n} {M : Matrix m n} (r r′ : Result M) → R r ≡ R r′
R-unique r r′ = ℕP.≤-antisym (R≤ r r′) (R≤ r′ r)

-- Re-presenting a Smith form of B as one of A, along an equivalence A ~ B.
transfer : ∀ {m n} {M N : Matrix m n} → Equivalent M N → Result N → Result M
transfer e r = record { D = Result.D r ; equivalent = eq-trans e (Result.equivalent r) ; normal = Result.normal r }

R-invariant : ∀ {m n} {M N : Matrix m n} (e : Equivalent M N) (r : Result M) (r′ : Result N) → R r ≡ R r′
R-invariant e r r′ = R-unique r (transfer e r′)

-- Equal sums of orders for two Smith forms of one matrix, up to the common rank.
δ-unique : ∀ {m n} {M : Matrix m n} (r r′ : Result M) j → j ≤ R r → δ (Result.normal r) j ≡ δ (Result.normal r′) j
δ-unique r r′ j le = P.trans (P.sym (δ-vsum nrm j le)) (P.trans (exponent-sum-unique T r r′ j
    (ℕP.≤-trans le (rk≤rows nrm)) (ℕP.≤-trans le (rk≤cols nrm)) nz nz′) (δ-vsum nrm′ j le′))
  where
  nrm = Result.normal r
  nrm′ = Result.normal r′
  le′ : j ≤ rk nrm′
  le′ = P.subst (j ≤_) (R-unique r r′) le
  nz = λ i l → factor-nz nrm i (ℕP.<-≤-trans l le)
  nz′ = λ i l → factor-nz nrm′ i (ℕP.<-≤-trans l le′)

δ-invariant : ∀ {m n} {M N : Matrix m n} (e : Equivalent M N) (r : Result M) (r′ : Result N) j → j ≤ R r →
  δ (Result.normal r) j ≡ δ (Result.normal r′) j
δ-invariant e r r′ j le = δ-unique r (transfer e r′) j le

-- The orders themselves agree: σ j = δ (j+1) − δ j.
σ-unique : ∀ {m n} {M : Matrix m n} (r r′ : Result M) j → suc j ≤ R r → σ (Result.normal r) j ≡ σ (Result.normal r′) j
σ-unique r r′ j le = ℕP.+-cancelˡ-≡ (δ (Result.normal r) j) _ _
  (P.trans (P.sym (δ-snoc (Result.normal r) j)) (P.trans (δ-unique r r′ (suc j) le)
    (P.trans (δ-snoc (Result.normal r′) j) (P.cong (_+ σ (Result.normal r′) j) (P.sym (δ-unique r r′ j (ℕP.≤-trans (ℕP.n≤1+n j) le)))))))
  where open import Data.Nat.Base using (_+_)

σ-invariant : ∀ {m n} {M N : Matrix m n} (e : Equivalent M N) (r : Result M) (r′ : Result N) j → suc j ≤ R r →
  σ (Result.normal r) j ≡ σ (Result.normal r′) j
σ-invariant e r r′ j le = σ-unique r (transfer e r′) j le
