{-# OPTIONS --safe --without-K #-}
-- Composition inequality for specialization profiles: composing with rectangular matrices cannot decrease the sums
-- of the smallest orders.
--
-- Let A be m × n, P be p × m, Q be n × q over K[t] (K a field), and let rA, rB be Smith forms of A and of P·A·Q. Then
--   * `rank-restrict`:   R(P·A·Q) ≤ R(A);
--   * `δ-restrict`:      for j ≤ R(P·A·Q),  δ_j(A) ≤ δ_j(P·A·Q), where δ_j is the sum of the j smallest t-orders
--     (`Algebra.SpecializationProfile.δ`);
-- Proof. The product of the first j pivots of A divides every j-minor of A (`Algebra.SmithDivisors.Divisors.divides`),
-- hence every j-minor of P·A·Q (`Algebra.MinorMonotone.sandwich`, Cauchy–Binet). The product of the first j pivots of
-- P·A·Q is divisible by every common divisor of its j-minors (`Divisors.greatest`). So prefix_j(A) divides prefix_j(PAQ),
-- and the t-adic valuation is monotone for divisibility (`valuation-dvd`). If R(A) < j ≤ R(PAQ), then prefix_j(A) = 0
-- would divide a nonzero product of pivots.
-- The inequality concerns sums of the j smallest orders, not individual orders. Example: A = [1], P = [t], Q = [1] gives
-- σ(A) = (0) and σ(P·A·Q) = (1): the order increases and the rank of the specialization A(0) drops from 1 to 0.
-- Reference: F. R. Gantmacher, The Theory of Matrices, Vol. 1, Ch. I §2 (Binet–Cauchy) and Ch. VI §3.
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
open import Relation.Binary.Definitions using (DecidableEquality)
module Algebra.SpecializationProfile.Restriction {A : Set}
  {_⊕_ _⊗_ : A → A → A} {⊖_ : A → A} {𝟘 𝟙 : A}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (_≟_ : DecidableEquality A)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (1≢0 : 𝟙 ≢ 𝟘)
  where

open import Algebra.Bundles using (CommutativeRing)
open import Algebra.Polynomial.Base isField using (polyRing)
open import Algebra.SpecializationProfile isField _≟_ inverse 1≢0
open import Algebra.SmithDivisors polyRing using (factor; prefix; Divides; module Divisors)
open import Algebra.SmithLocalExponents polyRing using (product-nz)
open import Algebra.MinorMonotone polyRing using (sandwich)
open import Algebra.UniformizerValuation polyRing using (valuation-dvd)
import Algebra.SmithShape polyRing as S
open S using (Result)
open import Matrix.Base (CommutativeRing.semiring polyRing) using (Matrix; _·_)
open import Data.Nat.Base as ℕ using (ℕ; suc; _≤_)
open import Relation.Nullary using (¬_)
import Data.Nat.Properties as ℕP
import Relation.Binary.PropositionalEquality as P

module _ {m n p q} {M : Matrix m n} (Pm : Matrix p m) (Qm : Matrix n q)
  (rA : Result M) (rB : Result (Pm · M · Qm)) where
  private
    nA = Result.normal rA
    nB = Result.normal rB

    -- prefix_k(A) divides prefix_k(P·A·Q) when k ≤ p, q.
    divides-prefix : ∀ k → k ≤ p → k ≤ q → prefix nA k S.∥ prefix nB k
    module DA = Divisors rA
    module DB = Divisors rB

    divisible : ∀ k → Divides (Pm · M · Qm) k (prefix nA k)
    divisible k = sandwich {k = k} {d = prefix nA k} {A = M} Pm Qm (DA.divides k)

    divides-prefix k kp kq = DB.greatest {k} kp kq (prefix nA k) (divisible k)

  rank-restrict : R rB ≤ R rA
  rank-restrict = ℕP.≮⇒≥ λ lt → product-nz T (factor nB) (suc (R rA))
    (λ i l → factor-nz nB i (ℕP.<-≤-trans l lt))
    (zero-∥ {prefix nA (suc (R rA))} (prefix-rk nA)
      (divides-prefix (suc (R rA)) (ℕP.≤-trans lt (rk≤rows nB)) (ℕP.≤-trans lt (rk≤cols nB))))

  δ-restrict : ∀ j → j ≤ R rB → δ nA j ≤ δ nB j
  δ-restrict j le = P.subst₂ _≤_ (δ-prefix nA j leA) (δ-prefix nB j le)
    (valuation-dvd T (prefix nA j) (prefix nB j) (product-nz T (factor nA) j (λ i lt → factor-nz nA i (ℕP.<-≤-trans lt leA)))
      (product-nz T (factor nB) j (λ i lt → factor-nz nB i (ℕP.<-≤-trans lt le)))
      (divides-prefix j (ℕP.≤-trans le (rk≤rows nB)) (ℕP.≤-trans le (rk≤cols nB))))
    where leA : j ≤ R rA
          leA = ℕP.≤-trans le rank-restrict
