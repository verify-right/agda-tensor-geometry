{-# OPTIONS --safe --without-K #-}
-- Grouping of polynomial label counts.
--
-- L n charges for n + 1 labels. Replacing the count n by
-- B(s, n) = (n + 1)^s ∸ 1, the lifted inequality
--   1 + B(s, n) ≤ (1 + B(s, a))(1 + B(s, b))
-- is one hypothesis of Grouping. The resulting charge is L (B s n).
open import Algebra.Bundles using (CommutativeMonoid)
module Arithmetic.PowerGrouping {c e o} (commutativeMonoid : CommutativeMonoid c e)
  (let open CommutativeMonoid commutativeMonoid)
  (_≤_ : Carrier → Carrier → Set o)
  (≤-reflexive : ∀ {x y} → x ≈ y → x ≤ y)
  (≤-trans : ∀ {x y z} → x ≤ y → y ≤ z → x ≤ z)
  (∙-mono : ∀ {x y u v} → x ≤ y → u ≤ v → (x ∙ u) ≤ (y ∙ v)) where

open import Data.Nat.Base using (ℕ)
open import Arithmetic.LabelPower using (B; lift)
open import Arithmetic.LinearOverhead commutativeMonoid _≤_ ≤-reflexive ≤-trans ∙-mono
  using (Grouping)

powers : ∀ (L : ℕ → Carrier) s → Grouping L → Grouping (λ n → L (B s n))
powers L s group {n} a b le = group {B s n} (B s a) (B s b) (lift s n a b le)
