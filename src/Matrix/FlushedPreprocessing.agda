{-# OPTIONS --safe --without-K #-}
-- Exact-rank preprocessing for the determinant bound: rank factorization followed by divisibility.
--
-- Setting. Y is an s × s integer matrix, for example Y = 2^b·Z·U with Z the integral scaling of a low-rank block and U
-- an integral matrix produced by the column flush (`Arithmetic.GreedyFlush`, `Arithmetic.MomentCurveHitting`). A flush
-- changes the basis exactly (U is a matrix over ℤ whose rank-preserving properties are `flush-spans` and
-- `flush-complete`), so no error enters between the flush and the rank factorization. The perturbation is
-- Y + 2^t·G with G integral.
--
-- Proved here (no hypothesis beyond the type):
--   * `preprocess`: there is r with Rank Y r (determinantal rank over ℚ) and 2^(t·(s − r)) ∣ det (Y + 2^t·G).
--     Proof: `Matrix.RankFactorization.rank-factorization` gives Y = J·F with J : s × r, F : r × s, and
--     `Matrix.DeterminantDivisibility.det-divisible` applies to J·F + 2^t·G.
--   * `preprocess-lower`: if det (Y + 2^t·G) ≠ 0 then 2^(t·(s − r)) ≤ |det (Y + 2^t·G)|.
--   * `preprocess-stage`: `preprocess` as an `Algebra.CertifiedStage.Stage` whose postcondition is the divisibility
--     statement; its resource profile is a parameter, which this module does not measure.
-- Not proved here: that Y = Z·U has rank at most rank Z (this needs the rank of a product), and the flush output
-- bounds on the heights of U. Those are inputs to a client, not consequences of this module.
module Matrix.FlushedPreprocessing where

open import Data.Nat.Base using (ℕ; _∸_; _*_; _^_; _≤_)
open import Data.Integer.Base as ℤ using (ℤ; +_)
import Data.Integer.Properties as ZP
open import Data.Integer.Divisibility.Signed using (_∣_)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Unit.Base using (⊤; tt)
open import Relation.Nullary.Negation using (¬_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst)
open import Algebra.Bundles using (CommutativeRing)
open import Matrix.Base (CommutativeRing.semiring ZP.+-*-commutativeRing) using (Matrix; _·_; _≋_)
open import Matrix.Determinant ZP.+-*-commutativeRing using (det; det-cong)
open import Arithmetic.DiagonalNecessity using (pw)
open import Arithmetic.IntegerRational using (ι)
open import Arithmetic.RationalRank using (Rank)
open import Matrix.RankFactorization using (rank-factorization)
open import Matrix.DeterminantDivisibility using (Perturbed; det-divisible; det-lower-bound)
open import Algebra.CertifiedStage using (Stage; stage)
open import Algebra.ResourceComposition using (Profile)

-- The perturbed matrix Y + 2^t·G.
perturb : ∀ {s} → ℕ → Matrix s s → Matrix s s → Matrix s s
perturb t Y G i j = Y i j ℤ.+ pw 2 t ℤ.* G i j

private
  perturbed≡ : ∀ {s r} t (J : Matrix s r) (F : Matrix r s) (Y G : Matrix s s) → J · F ≋ Y →
    ∀ i j → Perturbed t J F G i j ≡ perturb t Y G i j
  perturbed≡ t J F Y G eq i j = cong (λ z → z ℤ.+ pw 2 t ℤ.* G i j) (eq i j)

-- Divisibility of the determinant in the form used downstream.
Divisible : ∀ {s} → ℕ → ℕ → Matrix s s → Set
Divisible {s} t r M = pw 2 (t * (s ∸ r)) ∣ det M

-- The facts about a factorization, as a function of the factorization itself (no matching on a computed term).
private
  Fact : ∀ {s} → ℕ → Matrix s s → Matrix s s → Set
  Fact {s} t Y G = Σ ℕ λ r → Σ (Matrix s r) λ J → Σ (Matrix r s) λ F → (J · F ≋ Y) × Rank (λ i j → ι (Y i j)) r

  det≡ : ∀ {s} t (Y G : Matrix s s) (f : Fact t Y G) →
    det (Perturbed t (proj₁ (proj₂ f)) (proj₁ (proj₂ (proj₂ f))) G) ≡ det (perturb t Y G)
  det≡ t Y G (r , J , F , eq , rk) = det-cong (perturbed≡ t J F Y G eq)

preprocess : ∀ {s} t (Y G : Matrix s s) →
  Σ ℕ λ r → Rank (λ i j → ι (Y i j)) r × Divisible t r (perturb t Y G)
preprocess t Y G = go (rank-factorization Y)
  where
  go : Fact t Y G → Σ ℕ λ r → Rank (λ i j → ι (Y i j)) r × Divisible t r (perturb t Y G)
  go f@(r , J , F , eq , rk) = r , rk , subst (pw 2 (t * (_ ∸ r)) ∣_) (det≡ t Y G f) (det-divisible t J F G)

preprocess-lower : ∀ {s} t (Y G : Matrix s s) → ¬ (det (perturb t Y G) ≡ + 0) →
  Σ ℕ λ r → Rank (λ i j → ι (Y i j)) r × 2 ^ (t * (s ∸ r)) ≤ ℤ.∣ det (perturb t Y G) ∣
preprocess-lower t Y G ne = go (rank-factorization Y)
  where
  go : Fact t Y G → Σ ℕ λ r → Rank (λ i j → ι (Y i j)) r × 2 ^ (t * (_ ∸ r)) ≤ ℤ.∣ det (perturb t Y G) ∣
  go f@(r , J , F , eq , rk) = r , rk ,
    subst (λ d → 2 ^ (t * (_ ∸ r)) ≤ ℤ.∣ d ∣) (det≡ t Y G f) (det-lower-bound t J F G (λ z → ne (trans (sym (det≡ t Y G f)) z)))

-- As a certified stage Y ↦ (r, Y + 2^t·G). Its postcondition is the divisibility statement; the resource profile is
-- supplied by the caller and is not measured here.
preprocess-stage : ∀ {s} t (G : Matrix s s) → Profile →
  Stage (Matrix s s) (Σ ℕ λ r → Matrix s s) (λ _ → ⊤) (λ p → Divisible t (proj₁ p) (proj₂ p))
preprocess-stage t G prof = stage (λ Y → proj₁ (preprocess t Y G) , perturb t Y G)
  (λ Y _ → proj₂ (proj₂ (preprocess t Y G))) prof
