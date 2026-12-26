{-# OPTIONS --safe --without-K #-}
-- A rational lower bound d/n for q − log₂ v can be checked by powers.
-- Arithmetic tensor geometry, Theorem 2.1, final comparison.
-- https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Arithmetic-tensor-geometry-December-11-2026/paper.pdf#page=6
module Matrix.DyadicExponent where

open import Data.Nat.Base using (ℕ; zero; suc; _*_; _^_; _≤_; z≤n; s≤s)
import Data.Nat.Properties as N
open import Data.Integer.Base using (+_; +≤+)
open import Data.Rational.Base as R using (ℚ; 0ℚ; 1ℚ; nonNegative; positive)
import Data.Rational.Properties as Q
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂)
open import Arithmetic.IntegerRational using (reflect-≤)
open import Algebra.RationalAMGM using (qpow; qpow-mono; qpow-pos; qpow-*)
open import Matrix.DyadicDeterminantBound using (2ⁿ; 2ⁿ-add; 2ⁿ-positive)

private
  reflect : ∀ a b → 2ⁿ a R.≤ 2ⁿ b → a ≤ b
  reflect a b h with reflect-≤ {+ (2 ^ a)} {+ (2 ^ b)} h
  ... | +≤+ le = N.≮⇒≥ λ lt → N.≤⇒≯ le (N.^-monoʳ-< 2 (s≤s (s≤s z≤n)) lt)

  one : ∀ n → qpow 1ℚ n ≡ 1ℚ
  one zero = refl
  one (suc n) = trans (Q.*-identityˡ _) (one n)

  commute : ∀ v m n → qpow (qpow v m) n ≡ qpow (qpow v n) m
  commute v zero n = one n
  commute v (suc m) n = trans (qpow-* v (qpow v m) n) (cong (qpow v n R.*_) (commute v m n))

  power : ∀ a n → qpow (2ⁿ a) n ≡ 2ⁿ (n * a)
  power a zero = refl
  power a (suc n) = trans (cong (2ⁿ a R.*_) (power a n)) (sym (2ⁿ-add a (n * a)))

  lift-bound : ∀ a v w n → 0ℚ R.≤ v → 2ⁿ a R.* v R.≤ w →
    2ⁿ (a * n) R.* qpow v n R.≤ qpow w n
  lift-bound a v w n p h = Q.≤-trans (Q.≤-reflexive
    (trans (cong (R._* qpow v n) (trans (cong 2ⁿ (N.*-comm a n)) (sym (power a n))))
      (sym (qpow-* (2ⁿ a) v n))))
    (qpow-mono (Q.≤-trans (Q.≤-reflexive (sym (Q.*-zeroʳ (2ⁿ a))))
      (Q.*-monoˡ-≤-nonNeg (2ⁿ a) {{nonNegative (Q.<⇒≤ (2ⁿ-positive a))}} p)) h n)

dyadic-exponent : ∀ q s k d n v → 0ℚ R.< v →
  2ⁿ d R.* qpow v n R.≤ 2ⁿ (q * n) →
  2ⁿ (q * s) R.≤ 2ⁿ k R.* qpow v s → d * s ≤ k * n
dyadic-exponent q s k d n v pos cert bound = reflect (d * s) (k * n)
  (Q.*-cancelʳ-≤-pos (qpow (qpow v n) s) {{positive (qpow-pos (qpow-pos pos n) s)}}
    (Q.≤-trans (lift-bound d _ _ s (Q.<⇒≤ (qpow-pos pos n)) cert)
    (Q.≤-trans (Q.≤-reflexive exchange)
    (Q.≤-trans (qpow-mono (Q.<⇒≤ (2ⁿ-positive (q * s))) bound n)
      (Q.≤-reflexive (trans (qpow-* (2ⁿ k) (qpow v s) n)
        (cong₂ R._*_ (trans (power k n) (cong 2ⁿ (N.*-comm n k))) (commute v s n))))))))
  where
  exchange : qpow (2ⁿ (q * n)) s ≡ qpow (2ⁿ (q * s)) n
  exchange = trans (cong (λ x → qpow x s) (sym (power n q)))
    (trans (commute (2ⁿ n) q s) (trans (cong (λ x → qpow x q)
      (trans (power n s) (trans (cong 2ⁿ (N.*-comm s n)) (sym (power s n)))))
      (trans (commute (2ⁿ s) n q) (cong (λ x → qpow x n) (power s q)))))
