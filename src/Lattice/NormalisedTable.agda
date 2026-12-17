{-# OPTIONS --safe --without-K #-}
-- Normalised rational table of joint multiplicities.
-- For an ℕ-table m with Σ_{k<K} m k = N and N > 0 (for example the flattened joint-grade table of
-- `Lattice.JointGrade`, whose total telescopes by `reconstruct`), the table m k / N is a probability table:
-- every entry is nonnegative (`nonneg`) and the entries sum to 1 (`sums-to-one`).
-- The embedding ℕ → ℚ is n ↦ 1 + ⋯ + 1 (`embed`); additivity is `embed-+`.
module Lattice.NormalisedTable where

open import Data.Nat.Base as N using (ℕ; zero; suc)
open import Data.Rational.Base using (ℚ; 0ℚ; 1ℚ; _+_; _*_; 1/_; NonNegative; Positive)
open import Data.Rational.Properties
  using (+-assoc; +-identityˡ; +-identityʳ; *-distribʳ-+; *-zeroˡ; *-inverseʳ; pos⇒nonZero;
         nonNeg+nonNeg⇒nonNeg; pos+nonNeg⇒pos; nonNeg*nonNeg⇒nonNeg; pos⇒nonNeg)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂)

embed : ℕ → ℚ
embed zero = 0ℚ
embed (suc n) = 1ℚ + embed n

embed-+ : ∀ a b → embed (a N.+ b) ≡ embed a + embed b
embed-+ zero b = sym (+-identityˡ (embed b))
embed-+ (suc a) b = trans (cong (1ℚ +_) (embed-+ a b)) (sym (+-assoc 1ℚ (embed a) (embed b)))

embed-nonneg : ∀ n → NonNegative (embed n)
embed-nonneg zero = _
embed-nonneg (suc n) = nonNeg+nonNeg⇒nonNeg 1ℚ {{_}} (embed n) {{embed-nonneg n}}

embed-pos : ∀ n → Positive (embed (suc n))
embed-pos n = pos+nonNeg⇒pos 1ℚ {{_}} (embed n) {{embed-nonneg n}}

Σℕ : ℕ → (ℕ → ℕ) → ℕ
Σℕ zero m = 0
Σℕ (suc K) m = Σℕ K m N.+ m K

Σℚ : ℕ → (ℕ → ℚ) → ℚ
Σℚ zero f = 0ℚ
Σℚ (suc K) f = Σℚ K f + f K

scale-sum : ∀ K (m : ℕ → ℕ) c → Σℚ K (λ k → embed (m k) * c) ≡ embed (Σℕ K m) * c
scale-sum zero m c = sym (*-zeroˡ c)
scale-sum (suc K) m c = trans (cong (_+ embed (m K) * c) (scale-sum K m c))
  (trans (sym (*-distribʳ-+ c (embed (Σℕ K m)) (embed (m K)))) (cong (_* c) (sym (embed-+ (Σℕ K m) (m K)))))

module _ (n : ℕ) where
  private
    instance
      nz = pos⇒nonZero (embed (suc n)) {{embed-pos n}}
  -- Normalisation by the total N = suc n.
  normalise : (ℕ → ℕ) → ℕ → ℚ
  normalise m k = embed (m k) * 1/ embed (suc n)

  nonneg : ∀ m k → NonNegative (normalise m k)
  nonneg m k = nonNeg*nonNeg⇒nonNeg (embed (m k)) {{embed-nonneg (m k)}} (1/ embed (suc n))
    {{pos⇒nonNeg (1/ embed (suc n)) {{inv-pos}}}}
    where
    open import Data.Rational.Properties using (1/pos⇒pos)
    inv-pos = 1/pos⇒pos (embed (suc n)) {{embed-pos n}}

  sums-to-one : ∀ K m → Σℕ K m ≡ suc n → Σℚ K (normalise m) ≡ 1ℚ
  sums-to-one K m total = trans (scale-sum K m (1/ embed (suc n)))
    (trans (cong (λ t → embed t * 1/ embed (suc n)) total) (*-inverseʳ (embed (suc n))))
