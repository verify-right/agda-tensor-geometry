{-# OPTIONS --safe --without-K #-}
-- Rank form of the dyadic determinant bound (`Matrix.DyadicDeterminantBound.dyadic-bound`).
--
-- Let B₀ = Z₀ + G₀ be s × s over ℚ with
--   * Z₀ of determinantal rank ρ ≤ R (`Arithmetic.RationalRank.Rank`) and 2^b·Z₀ = ι M for an integer matrix M,
--   * G₀ = 2^q·ι G for an integer matrix G, q ∈ ℕ.
-- If det B₀ ≠ 0 then
--     2^(q·s) ≤ 2^((b+q)·R) · |det B₀|        (`dyadic-rank-bound`), i.e. |det B₀| ≥ 2^(q·s − (b+q)·R).
-- Steps. (1) Rank is unchanged by the scalar 2^b (`rank-scale`: every k × k minor is multiplied by 2^(b·k) ≠ 0),
-- so ι M has rank ρ. (2) `Matrix.RankFactorization.rank-factorization` writes M = J·F over ℤ through r columns, with
-- Rank (ι M) r, hence r = ρ (`Arithmetic.RationalRank.unique`). (3) 2^b·B₀ = ι (J·F + 2^(b+q)·G), and
-- `Matrix.DyadicDeterminantBound.dyadic-bound` applies with R := r. (4) The bound weakens from r to R ≥ r.
-- The factorization is integral without enlarging b: M itself is factored (Smith normal form).
module Matrix.DyadicRankBound where

open import Data.Nat.Base as ℕ using (ℕ; _≤_; _+_; _*_)
open import Data.Fin.Base using (Fin)
open import Data.Integer.Base as ℤ using (ℤ; +_)
import Data.Integer.Properties as ZP
import Data.Nat.Properties as NP
open import Data.Product.Base using (Σ; _×_; _,_)
open import Data.Rational.Base as ℚ using (ℚ; 0ℚ; ∣_∣)
import Data.Rational.Base as ℚB
import Data.Rational.Properties as QP
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong; cong₂; subst; subst₂; module ≡-Reasoning)
open import Algebra.Bundles using (CommutativeRing)
open import Matrix.Base (CommutativeRing.semiring ZP.+-*-commutativeRing) using (Matrix; _·_; _≋_)
import Matrix.Determinant QP.+-*-commutativeRing as DQ
open import Arithmetic.IntegerRational using (ι)
import Arithmetic.IntegerRational as IR
open import Arithmetic.RationalRank using (Rank; rank; unique)
open import Matrix.RankFactorization using (rank-factorization)
open import Matrix.DeterminantDivisibility using (Perturbed)
open import Matrix.DyadicDeterminantBound
open import Arithmetic.DiagonalNecessity using (pw)

private
  zero-mul : ∀ {p x} → ℚB.0ℚ ℚB.< p → p ℚB.* x ≡ 0ℚ → x ≡ 0ℚ
  zero-mul {p} {x} pos e = QP.∣p∣≡0⇒p≡0 x (QP.≤-antisym ≤0 (QP.0≤∣p∣ x))
    where
    abs-p : ∣ p ∣ ≡ p
    abs-p = QP.0≤p⇒∣p∣≡p (QP.<⇒≤ pos)
    pr : ℚB.Positive p
    pr = ℚB.positive pos
    ≤0 : ∣ x ∣ ℚB.≤ 0ℚ
    ≤0 = QP.*-cancelˡ-≤-pos p {{pr}} (QP.≤-reflexive (trans (cong (ℚB._* ∣ x ∣) (sym abs-p))
      (trans (sym (QP.∣p*q∣≡∣p∣*∣q∣ p x)) (trans (cong ∣_∣ e) (sym (QP.*-zeroʳ p))))))

-- Rank is unchanged by multiplying the matrix by 2^b (entrywise, up to pointwise equality).
rank-scale : ∀ {m n r} b (A A′ : Fin m → Fin n → ℚ) → (∀ i j → A′ i j ≡ 2ⁿ b ℚB.* A i j) →
  Rank A r → Rank A′ r
rank-scale {r = r} b A A′ eq (rank (i , j , ne) mx) = rank (i , j , nz) max
  where
  minor-eq : ∀ {k} (u : Fin k → Fin _) (v : Fin k → Fin _) →
    DQ.det (λ a c → A′ (u a) (v c)) ≡ 2ⁿ (b * k) ℚB.* DQ.det (λ a c → A (u a) (v c))
  minor-eq {k} u v = trans (DQ.det-cong (λ a c → eq (u a) (v c))) (det-scaled {k} b (λ a c → A (u a) (v c)))
  nz : DQ.det (λ a c → A′ (i a) (j c)) ≢ 0ℚ
  nz e = ne (zero-mul (2ⁿ-positive (b * r)) (trans (sym (minor-eq i j)) e))
  max : ∀ {k} (u : Fin k → Fin _) (v : Fin k → Fin _) → DQ.det (λ a c → A′ (u a) (v c)) ≢ 0ℚ → k ≤ r
  max {k} u v d = mx u v (λ e → d (trans (minor-eq u v) (trans (cong (2ⁿ (b * k) ℚB.*_) e) (QP.*-zeroʳ (2ⁿ (b * k))))))

module _ {s : ℕ} (R b q : ℕ) (Z₀ G₀ B₀ : Fin s → Fin s → ℚ) (M G : Matrix s s)
  (ρ : ℕ) (rk : Rank Z₀ ρ) (ρ≤R : ρ ≤ R)
  (hM : ∀ i j → ι (M i j) ≡ 2ⁿ b ℚB.* Z₀ i j)
  (hG : ∀ i j → G₀ i j ≡ 2ⁿ q ℚB.* ι (G i j))
  (hB : ∀ i j → B₀ i j ≡ Z₀ i j ℚB.+ G₀ i j)
  where

  dyadic-rank-bound : DQ.det B₀ ≢ 0ℚ → 2ⁿ (q * s) ℚB.≤ 2ⁿ ((b + q) * R) ℚB.* ∣ DQ.det B₀ ∣
  dyadic-rank-bound nz = step (rank-factorization M)
    where
    step : (Σ ℕ λ r → Σ (Matrix s r) λ J → Σ (Matrix r s) λ F → (J · F ≋ M) × Rank (λ i j → ι (M i j)) r) →
      2ⁿ (q * s) ℚB.≤ 2ⁿ ((b + q) * R) ℚB.* ∣ DQ.det B₀ ∣
    step (r , J , F , fac , rkM) = QP.≤-trans (dyadic-bound b q J F G B₀ scaled nz) weaken
      where
      r≡ρ : r ≡ ρ
      r≡ρ = unique rkM (rank-scale b Z₀ (λ i j → ι (M i j)) hM rk)
      r≤R : r ≤ R
      r≤R = subst (_≤ R) (sym r≡ρ) ρ≤R
      weaken : 2ⁿ ((b + q) * r) ℚB.* ∣ DQ.det B₀ ∣ ℚB.≤ 2ⁿ ((b + q) * R) ℚB.* ∣ DQ.det B₀ ∣
      weaken = QP.*-monoʳ-≤-nonNeg ∣ DQ.det B₀ ∣ {{ℚB.nonNegative (QP.0≤∣p∣ (DQ.det B₀))}}
        (2ⁿ-mono (NP.*-monoʳ-≤ (b + q) r≤R))
      scaled : ∀ i j → 2ⁿ b ℚB.* B₀ i j ≡ ι (Perturbed (b + q) J F G i j)
      scaled i j = begin
        2ⁿ b ℚB.* B₀ i j ≡⟨ cong (2ⁿ b ℚB.*_) (hB i j) ⟩
        2ⁿ b ℚB.* (Z₀ i j ℚB.+ G₀ i j) ≡⟨ QP.*-distribˡ-+ (2ⁿ b) (Z₀ i j) (G₀ i j) ⟩
        2ⁿ b ℚB.* Z₀ i j ℚB.+ 2ⁿ b ℚB.* G₀ i j ≡⟨ cong₂ ℚB._+_ (sym (hM i j)) (cong (2ⁿ b ℚB.*_) (hG i j)) ⟩
        ι (M i j) ℚB.+ 2ⁿ b ℚB.* (2ⁿ q ℚB.* ι (G i j)) ≡⟨ cong₂ ℚB._+_ (cong ι (sym (fac i j))) (sym (QP.*-assoc (2ⁿ b) (2ⁿ q) (ι (G i j)))) ⟩
        ι ((J · F) i j) ℚB.+ (2ⁿ b ℚB.* 2ⁿ q) ℚB.* ι (G i j) ≡⟨ cong (ι ((J · F) i j) ℚB.+_) (cong (ℚB._* ι (G i j)) (sym (2ⁿ-add b q))) ⟩
        ι ((J · F) i j) ℚB.+ 2ⁿ (b + q) ℚB.* ι (G i j) ≡⟨ cong (ι ((J · F) i j) ℚB.+_) (sym (IR.*-homo (pw 2 (b + q)) (G i j))) ⟩
        ι ((J · F) i j) ℚB.+ ι (pw 2 (b + q) ℤ.* G i j) ≡⟨ sym (IR.+-homo ((J · F) i j) (pw 2 (b + q) ℤ.* G i j)) ⟩
        ι (Perturbed (b + q) J F G i j) ∎
        where open ≡-Reasoning
