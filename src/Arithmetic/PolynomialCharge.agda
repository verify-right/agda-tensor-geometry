{-# OPTIONS --safe --without-K #-}
-- Removing a polynomial label charge.
--
-- From k · a ≤ k · b ∙ L(B(s, kD)) for every k, Cost.eliminate gives a ≤ b.
-- The charge is grouped by PowerGrouping, so the error fed to eliminate is
-- L(B(s, kD)) rather than a linear count. B(s, 0) = 0, so the k = 0 case
-- is ε ≤ L 0. When that bound is known, the hypothesis is needed only for
-- positive k.
open import Algebra.Bundles using (CommutativeMonoid)
module Arithmetic.PolynomialCharge {c e o} (commutativeMonoid : CommutativeMonoid c e)
  (let open CommutativeMonoid commutativeMonoid)
  (_≤_ : Carrier → Carrier → Set o)
  (≤-reflexive : ∀ {x y} → x ≈ y → x ≤ y)
  (≤-trans : ∀ {x y z} → x ≤ y → y ≤ z → x ≤ z)
  (∙-mono : ∀ {x y u v} → x ≤ y → u ≤ v → (x ∙ u) ≤ (y ∙ v)) where

open import Data.Nat.Base using (ℕ; zero; suc; _*_)
open import Data.Nat.Properties using (^-zeroˡ)
open import Relation.Binary.PropositionalEquality using (_≡_) renaming (refl to ≡-refl)
open import Algebra.Properties.CommutativeMonoid.Mult commutativeMonoid using (_×_)
open import Arithmetic.LabelPower using (B)
open import Arithmetic.LinearOverhead commutativeMonoid _≤_ ≤-reflexive ≤-trans ∙-mono
  using (Archimedean; Grouping; module Cost)
open import Arithmetic.PowerGrouping commutativeMonoid _≤_ ≤-reflexive ≤-trans ∙-mono
  using (powers)

-- (1)^s ∸ 1 = 0.
B-zero : ∀ s → B s 0 ≡ 0
B-zero s rewrite ^-zeroˡ s = ≡-refl

module At (L : ℕ → Carrier) (group : Grouping L) (s : ℕ) where
  open Cost (λ n → L (B s n)) (powers L s group) public

  -- Every repetition, including zero.
  remove : Archimedean → ∀ D a b →
    (∀ k → (k × a) ≤ ((k × b) ∙ L (B s (k * D)))) → a ≤ b
  remove arch D a b = eliminate arch D a b

  -- Positive repetitions, using ε ≤ L 0 at k = 0.
  from-positive : ε ≤ L 0 → Archimedean → ∀ D a b →
    (∀ k → (suc k × a) ≤ ((suc k × b) ∙ L (B s (suc k * D)))) → a ≤ b
  from-positive pos arch D a b hyp = eliminate arch D a b extend
    where
    extend : ∀ k → (k × a) ≤ ((k × b) ∙ L (B s (k * D)))
    extend zero rewrite B-zero s =
      ≤-trans (≤-reflexive (sym (identityˡ ε))) (∙-mono (≤-reflexive refl) pos)
    extend (suc k) = hyp k
