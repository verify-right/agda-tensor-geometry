{-# OPTIONS --safe --without-K #-}
-- A rational certificate form of Arithmetic tensor geometry, Theorem 2.1.
-- https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Arithmetic-tensor-geometry-December-11-2026/paper.pdf#page=6
-- e is the squared relative error. Choose t ≥ √(e/(1−e)) and
-- d/n ≤ q − log₂(1+t) by checking the two polynomial inequalities below.
module Matrix.SharedRankBound where

open import Data.Nat.Base as N using (ℕ)
open import Data.Fin.Base using (Fin)
open import Data.Integer.Base using (ℤ; +_)
open import Data.Product.Base using (_,_)
open import Data.Rational.Base using (ℚ; 0ℚ; 1ℚ; _+_; _-_; _*_; _≤_; nonNegative)
import Data.Rational.Properties as Q
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂)
open import Algebra.Bundles using (CommutativeRing)
open import Algebra.RationalAMGM using (ν; ν-*; ν-mono; qpow)
open import Algebra.RationalOrder using (square-nonneg)
open import Arithmetic.IntegerRational using (ι)
open import Arithmetic.RationalRank using (Rank; module Rank)
open import Arithmetic.RationalRankCompute using (rank-of)
open import Arithmetic.RationalRankMono using (rank-reindex)
open import Matrix.Base (CommutativeRing.semiring Q.+-*-commutativeRing) using (I)
open import Matrix.FrobeniusTriangle using (Mat; frob; qsum2-cong)
open import Matrix.DyadicDeterminantBound using (2ⁿ; 2ⁿ-positive)
open import Matrix.DyadicRankBound using (dyadic-rank-bound)
open import Matrix.DyadicExponent using (dyadic-exponent)
open import Matrix.RelativeDeterminant using (relative-det)
open import Matrix.MinorEnergy using (minor-rows; minor-cols; frob-I-reindex; frob-reindex)
open import Matrix.KernelRetention using (kernel-retention)
open import Matrix.SharedIdentity using (Embedding; module Blocks)
open import Ring.IntegerSolver Q.+-*-commutativeRing using (solve; _:=_; _:+_; _:-_; _:*_; con)

private
  retain : ∀ x y z → x ≤ y + z → ∀ e → z ≤ e * x → (1ℚ - e) * x ≤ y
  retain x y z h e le = Q.≮⇒≥ λ lt → Q.≤⇒≯
    (Q.≤-trans h (Q.+-mono-≤ (Q.≤-refl {y}) le))
    (Q.<-≤-trans (Q.+-mono-<-≤ lt (Q.≤-refl {e * x}))
      (Q.≤-reflexive (solve 2 (λ e x → (con (+ 1) :- e) :* x :+ e :* x := x) refl e x)))

module _ {m l R b q d n : ℕ} (Z G : Mat m l) (M H : Fin m → Fin l → ℤ)
  (rk : Rank Z R)
  (hz : ∀ i j → ι (M i j) ≡ 2ⁿ b * Z i j)
  (hg : ∀ i j → G i j ≡ 2ⁿ q * ι (H i j))
  (e t : ℚ) (nn : 0ℚ ≤ t) (ratio : e ≤ t * t * (1ℚ - e))
  (cert : 2ⁿ d * qpow (1ℚ + t) n ≤ 2ⁿ (q N.* n)) where

  private
    k = (b N.+ q) N.* R

  block-bound : ∀ {r} (u : Fin r → Fin m) (v : Fin r → Fin l) (E : Mat r r) →
    (∀ i j → Z (u i) (v j) + G (u i) (v j) ≡ I i j - E i j) →
    frob E ≤ e * ν r → ν d * ((1ℚ - e) * ν r) ≤ ν (k N.* n)
  block-bound {r} u v E eq small = finish (rank-of B)
    where
    B : Mat r r
    B i j = Z (u i) (v j) + G (u i) (v j)
    err : ∀ i j → I i j - B i j ≡ E i j
    err i j = trans (cong (I i j -_) (eq i j))
      (solve 2 (λ x y → x :- (x :- y) := y) refl (I i j) (E i j))

    open import Data.Product.Base using (Σ)
    finish : Σ ℕ (Rank B) → ν d * ((1ℚ - e) * ν r) ≤ ν (k N.* n)
    finish (s , rs) = Q.≤-trans
      (Q.*-monoˡ-≤-nonNeg (ν d) {{nonNegative (ν-mono {0} {d} N.z≤n)}} kept)
      (Q.≤-trans (Q.≤-reflexive (sym (ν-* d s))) (ν-mono comparison))
      where
      kept : (1ℚ - e) * ν r ≤ ν s
      kept = retain (ν r) (ν s) (frob E) (Q.≤-trans (kernel-retention rs)
        (Q.≤-reflexive (cong (λ x → ν s + x) (qsum2-cong (λ i j → cong₂ _*_ (err i j) (err i j)))))) e small
      energy : frob E ≤ ν s * (t * t)
      energy = Q.≤-trans small (Q.≤-trans
        (Q.*-monoʳ-≤-nonNeg (ν r) {{nonNegative (ν-mono {0} {r} N.z≤n)}} ratio)
        (Q.≤-trans (Q.≤-reflexive (Q.*-assoc (t * t) (1ℚ - e) (ν r)))
        (Q.≤-trans (Q.*-monoˡ-≤-nonNeg (t * t) {{nonNegative (square-nonneg t)}} kept)
          (Q.≤-reflexive (Q.*-comm (t * t) (ν s))))))
      comparison : d N.* s N.≤ k N.* n
      comparison =
        let f , g , nz = Rank.witness rs
            x = λ i → u (f i)
            y = λ j → v (g j)
            A = λ i j → Z (x i) (y j)
            D = λ i j → B (f i) (g j)
            ρ , ra = rank-of A
            lower = dyadic-rank-bound R b q A (λ i j → G (x i) (y j)) D
              (λ i j → M (x i) (y j)) (λ i j → H (x i) (y j)) ρ ra (rank-reindex x y Z rk ra)
              (λ i j → hz (x i) (y j)) (λ i j → hg (x i) (y j)) (λ _ _ → refl) nz
            upper = relative-det (λ i j → I (f i) (g j)) (λ i j → E (f i) (g j)) D t nn
              (frob-I-reindex f g (minor-cols B f g nz))
              (Q.≤-trans (frob-reindex f g (minor-rows B f g nz) (minor-cols B f g nz) E) energy)
              (λ i j → eq (f i) (g j))
        in dyadic-exponent q s k d n (1ℚ + t)
          (Q.positive⁻¹ _ {{Q.pos+nonNeg⇒pos 1ℚ t {{nonNegative nn}}}}) cert
          (Q.≤-trans lower (Q.*-monoˡ-≤-nonNeg (2ⁿ k) {{nonNegative (Q.<⇒≤ (2ⁿ-positive k))}} upper))

  module Shared {a c r : ℕ} (L : Embedding (a N.* r) m) (J : Embedding (c N.* r) l) where
    private module S = Blocks {a} {c} {m} {l} {r} L J

    shared-bound : Fin a → Fin c → (E : Mat m l) →
      (∀ i j → S.shared i j ≡ (Z i j + G i j) + E i j) →
      frob E ≤ e * frob S.shared → ν d * ((1ℚ - e) * ν r) ≤ ν (k N.* n)
    shared-bound u₀ v₀ E eq small =
      let u , v , h = S.select E e u₀ v₀ small
      in block-bound (S.row u) (S.col v) (S.block E u v) (entry u v) h
      where
      entry : ∀ u v i j → S.block Z u v i j + S.block G u v i j ≡ I i j - S.block E u v i j
      entry u v i j = trans (solve 2 (λ x y → x := (x :+ y) :- y) refl
        (Z x y + G x y) (E x y)) (cong (_- E x y) (trans (sym (eq x y)) (S.shared-block u v i j)))
        where
        x = S.row u i
        y = S.col v j
