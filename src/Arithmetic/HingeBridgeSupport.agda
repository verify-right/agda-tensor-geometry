{-# OPTIONS --safe --without-K #-}
-- The support hypothesis of `Arithmetic.ProfileMixture` from a rational
-- supporting slope.
--
-- Let f : ℚ → ℚ have the supporting slope s′, and let F, s : T → ℤ satisfy
-- ι (F t) = f (ι (units t)) and ι (s t) = s′ (ι (units t)). Then
--     s g · (units x − units g) ≤ F x − F g                      (`support-ℤ`):
-- this is `ObjectiveGapSeparable.support-increment` (agda-convex-geometry)
-- at integer points, since ι reflects ≤. With weights w j = s (g j) it gives
-- `ProfileMixture.Compare.transfer` (`transfer-supported`). The weights must
-- still be nonincreasing along the base profile and end nonnegative.
module Arithmetic.HingeBridgeSupport where

open import Data.Nat.Base using (ℕ; suc) renaming (_≤_ to _≤ₙ_; _<_ to _<ₙ_)
open import Data.Integer.Base using (ℤ; _*_; _-_; _≤_; 0ℤ)
open import Data.Rational.Base as ℚ using (ℚ)
open import Relation.Binary.PropositionalEquality using (_≡_; sym; trans; cong; cong₂; subst₂)
open import Arithmetic.RationalInclusion using (ι; ι-*)
open import Arithmetic.HingeBridgeCast using (ι-reflect; ι-sub)
open import Arithmetic.HingeRepresentationRational using (Supports)
open import Arithmetic.ObjectiveGapSeparable using (support-increment)
open import Arithmetic.ProfileMixture using (module Compare)

module _ {T : Set} (f s′ : ℚ → ℚ) (sup : Supports f s′) (units F s : T → ℤ)
         (value : ∀ t → ι (F t) ≡ f (ι (units t)))
         (slope : ∀ t → ι (s t) ≡ s′ (ι (units t))) where

  support-ℤ : ∀ g x → s g * (units x - units g) ≤ F x - F g
  support-ℤ g x = ι-reflect (subst₂ ℚ._≤_ (sym lhs) (sym rhs)
    (support-increment f s′ sup (ι (units g)) (ι (units x))))
    where
    lhs : ι (s g * (units x - units g)) ≡ s′ (ι (units g)) ℚ.* (ι (units x) ℚ.- ι (units g))
    lhs = trans (ι-* (s g) _) (cong₂ ℚ._*_ (slope g) (ι-sub (units x) (units g)))
    rhs : ι (F x - F g) ≡ f (ι (units x)) ℚ.- f (ι (units g))
    rhs = trans (ι-sub (F x) (F g)) (cong₂ ℚ._-_ (value x) (value g))

  transfer-supported : ∀ m (c : ℕ → ℤ) (g : ℕ → T) (x : ℕ → ℕ → T) n →
    (∀ p → p <ₙ m → 0ℤ ≤ c p) →
    (∀ j → j <ₙ n → s (g (suc j)) ≤ s (g j)) → 0ℤ ≤ s (g n) →
    (∀ k → k ≤ₙ n → 0ℤ ≤ Compare.gap m c g x units k) → 0ℤ ≤ Compare.gap m c g x F n
  transfer-supported m c g x n nn desc last =
    Compare.transfer m c g x units n F (λ j → s (g j)) nn desc last (λ p j _ _ → support-ℤ (g j) (x p j))
