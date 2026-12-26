{-# OPTIONS --safe --without-K #-}
-- Rank of a perturbed shared-index flattening: the rational form of
-- Arithmetic tensor geometry, Theorem 2.1 (rank under a norm error and a divisible error).
-- https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Arithmetic-tensor-geometry-December-11-2026/paper.pdf#page=6
--
-- Paper statement. Y is a product of shared indices, Y = Z + G + E with Z ∈ 2⁻ᵇℤ, G ∈ 2ᑫℤ,
-- ‖E‖_F ≤ ε‖Y‖_F, b ≥ 0, q ≥ 1, 0 ≤ ε < 1. Let r = rank flatten Y and R = rank flatten Z. Then
--     R ≥ (1 − ε²) r (q − log₂(1 + ε/√(1−ε²))) / (q + b).
--
-- Dictionary to `Matrix.SharedRankBound.shared-bound` (checked, not postulated):
--   Y            S.shared, the grouped identity blocks I_r of `Matrix.SharedIdentity` (hypothesis `eq`);
--   r            the block size; `Matrix.SharedIdentityRank.shared-rank` shows rank flatten Y = r;
--   ‖E‖_F ≤ ε‖Y‖_F   `frob E ≤ e * frob S.shared` with e = ε² (`frob` is the squared norm);
--   Z ∈ 2⁻ᵇℤ, G ∈ 2ᑫℤ   `hz`, `hg`: 2ᵇ·Z = ι M, G = 2ᑫ·ι H with M, H integer matrices;
--   R            `rk : Rank Z R`; any R with rank flatten Z ≤ R is allowed, which is the case R > s;
--   t            a rational with t ≥ ε/√(1−ε²), checked as e ≤ t²(1−e) (`ratio`), with t ≥ 0;
--   d/n          a rational lower bound for q − log₂(1+t), checked as 2ᵈ(1+t)ⁿ ≤ 2^(qn) (`cert`).
-- Conclusion (cleared form): d·(1−e)·r ≤ (b+q)·R·n, i.e. (1−ε²)·r·(d/n) ≤ (q+b)·R.
--
-- Scope of the rational form.
--   * R > s, where s = rank of the identity-block restriction of Z + G, needs no case split: the divisibility
--     bound `Matrix.DyadicRankBound.dyadic-rank-bound` holds for every R ≥ rank Z, and for R ≥ s it reads 1 ≤ |D|.
--   * Nonpositive coefficient: d is a natural number. If q − log₂(1+t) ≤ 0 take d = 0; the conclusion is 0 ≤ (b+q)·R·n.
--   * ε = 0: t = 0 and e = 0 satisfy `ratio`; the certificate 2ᵈ ≤ 2^(qn) holds for d = qn.
--   * The real-valued logarithm and square root are not formalized. A reader chooses any rational t, d/n satisfying
--     the two polynomial inequalities; every such choice yields a valid instance of the paper bound, and the
--     inequalities are decidable by evaluation (see `examples/agda/Matrix/RankRetentionTheoremExample.agda`).
--   * Not covered: a general Y of rank r that is not a product of shared indices. The paper restricts Theorem 2.1 to
--     products of shared indices, which are exactly the matrices `Blocks.shared`.
module Matrix.RankRetentionTheorem where

open import Data.Nat.Base as N using (ℕ)
open import Data.Fin.Base using (Fin)
open import Data.Integer.Base using (ℤ)
open import Data.Product.Base using (_×_; _,_)
open import Data.Rational.Base as R using (ℚ; 0ℚ; 1ℚ; _+_; _-_; _*_; _≤_; Positive)
import Data.Rational.Properties as Q
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong)
open import Arithmetic.IntegerRational using (ι)
open import Arithmetic.RationalRank using (Rank)
open import Algebra.RationalAMGM using (ν; ν-*; qpow)
open import Matrix.FrobeniusTriangle using (Mat; frob)
open import Matrix.DyadicDeterminantBound using (2ⁿ)
open import Matrix.SharedIdentity using (Embedding; module Blocks)
open import Matrix.SharedIdentityRank using (shared-rank)
import Matrix.SharedRankBound as SRB

module _ {m l R b q d n : ℕ} (Z G : Mat m l) (M H : Fin m → Fin l → ℤ)
  (rk : Rank Z R)
  (hz : ∀ i j → ι (M i j) ≡ 2ⁿ b * Z i j)
  (hg : ∀ i j → G i j ≡ 2ⁿ q * ι (H i j))
  (e t : ℚ) (nn : 0ℚ ≤ t) (ratio : e ≤ t * t * (1ℚ - e))
  (cert : 2ⁿ d * qpow (1ℚ + t) n ≤ 2ⁿ (q N.* n))
  {a c r : ℕ} (L : Embedding (a N.* r) m) (J : Embedding (c N.* r) l) where

  private module S = Blocks {a} {c} {m} {l} {r} L J

  -- The flattening of Y has rank r, and the cleared bound holds:
  --   d·((1−e)·r) ≤ ((b+q)·R)·n.
  rank-retention : Fin a → Fin c → (E : Mat m l) →
    (∀ i j → S.shared i j ≡ (Z i j + G i j) + E i j) →
    frob E ≤ e * frob S.shared →
    Rank S.shared r × ν d * ((1ℚ - e) * ν r) ≤ ν ((b N.+ q) N.* R) * ν n
  rank-retention u v E eq small =
    shared-rank L J u v ,
    Q.≤-trans (SRB.Shared.shared-bound {R = R} {b = b} {q = q} {d = d} {n = n} Z G M H rk hz hg e t nn ratio cert L J u v E eq small)
      (Q.≤-reflexive (ν-* ((b N.+ q) N.* R) n))

  -- The same bound for a rational ρ = d/n, given as ρ·n = d: (1−e)·r·ρ ≤ (b+q)·R.
  rank-retention-ratio : (ρ : ℚ) → .{{Positive (ν n)}} → ρ * ν n ≡ ν d →
    Fin a → Fin c → (E : Mat m l) →
    (∀ i j → S.shared i j ≡ (Z i j + G i j) + E i j) →
    frob E ≤ e * frob S.shared →
    ((1ℚ - e) * ν r) * ρ ≤ ν ((b N.+ q) N.* R)
  rank-retention-ratio ρ ρn u v E eq small = Q.*-cancelʳ-≤-pos (ν n) (Q.≤-trans step (proj₂ (rank-retention u v E eq small)))
    where
    open import Data.Product.Base using (proj₂)
    A = (1ℚ - e) * ν r
    step : (A * ρ) * ν n ≤ ν d * A
    step = Q.≤-reflexive (trans (Q.*-assoc A ρ (ν n))
      (trans (cong (A *_) ρn) (Q.*-comm A (ν d))))
