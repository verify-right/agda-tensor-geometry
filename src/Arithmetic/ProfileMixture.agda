{-# OPTIONS --safe --without-K #-}
-- A weighted prefix inequality for perturbations implies the same
-- comparison of sums on a geometric grid. Only the base profile must
-- be decreasing. All the other profiles may be in arbitrary order.
-- Related to weak majorization and to Gaussian.exists_gaussianRank_sum_loss_le
-- (gln 9924a353b, Model/Gaussian/ProductFormula/Rank.lean).
module Arithmetic.ProfileMixture where

open import Data.Nat.Base using (ℕ; suc; z≤n) renaming (_≤_ to _≤ₙ_; _<_ to _<ₙ_)
open import Data.Integer.Base using (ℤ; +_; _*_; _-_; _≤_; 0ℤ; +≤+; nonNegative)
import Data.Integer.Properties as Z
open import Data.Integer.Tactic.RingSolver using (solve-∀)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; subst)
open import Finite.SumZ using (sumZ; sumZ-cong; sumZ-swap; sumZ-scale; sumZ-sub)
open import Finite.SumZOrder using (sumZ-mono; sumZ-zeros)
open import Arithmetic.WeightedPrefixAbel using (weighted-prefix)
open import Arithmetic.GeometricSupport using (module Grid)

private
  commute : ∀ a b c → a * (b * c) ≡ b * (a * c)
  commute = solve-∀

  abel : ∀ n w D → (∀ j → j <ₙ n → w (suc j) ≤ w j) → 0ℤ ≤ w n →
         (∀ k → k ≤ₙ n → 0ℤ ≤ sumZ k D) → 0ℤ ≤ sumZ n (λ j → w j * D j)
  abel n w D desc last pre =
    Z.≤-trans (Z.≤-reflexive (sym (sumZ-zeros n (λ j _ → Z.*-zeroʳ (w j)))))
      (weighted-prefix w D (λ _ → 0ℤ) n desc last
        (λ k h → Z.≤-trans (Z.≤-reflexive (sumZ-zeros k (λ _ _ → refl))) (pre k h)))

module Compare {T : Set} (m : ℕ) (c : ℕ → ℤ) (g : ℕ → T) (x : ℕ → ℕ → T) where
  -- Difference of the transformed prefix sums, summed over profiles.
  gap : (T → ℤ) → ℕ → ℤ
  gap f k = sumZ m (λ p → c p * (sumZ k (λ j → f (x p j)) - sumZ k (λ j → f (g j))))

  private
    diff : (T → ℤ) → ℕ → ℤ
    diff f j = sumZ m (λ p → c p * (f (x p j) - f (g j)))

    swap : ∀ f k → sumZ k (diff f) ≡ gap f k
    swap f k = trans (sumZ-swap k m (λ j p → c p * (f (x p j) - f (g j))))
      (sumZ-cong m (λ p _ → trans (sumZ-scale k (c p) (λ j → f (x p j) - f (g j)))
        (cong (c p *_) (sumZ-sub k (λ j → f (x p j)) (λ j → f (g j))))))

  -- Support is needed only at the tested pairs, in the same units for
  -- every profile. There is no test of exact equality between real numbers.
  transfer : (units : T → ℤ) → ∀ n (F : T → ℤ) (w : ℕ → ℤ) →
    (∀ p → p <ₙ m → 0ℤ ≤ c p) →
    (∀ j → j <ₙ n → w (suc j) ≤ w j) → 0ℤ ≤ w n →
    (∀ p j → p <ₙ m → j <ₙ n → w j * (units (x p j) - units (g j)) ≤ F (x p j) - F (g j)) →
    (∀ k → k ≤ₙ n → 0ℤ ≤ gap units k) → 0ℤ ≤ gap F n
  transfer units n F w nn desc last support pre =
    Z.≤-trans (abel n w (diff units) desc last (λ k h → subst (0ℤ ≤_) (sym (swap units k)) (pre k h)))
      (Z.≤-trans (sumZ-mono n at-grade) (Z.≤-reflexive (swap F n)))
    where
    at-grade : ∀ j → j <ₙ n → w j * diff units j ≤ diff F j
    at-grade j jn = Z.≤-trans (Z.≤-reflexive (sym (sumZ-scale m (w j) (λ p → c p * (units (x p j) - units (g j))))))
      (sumZ-mono m (λ p pm → Z.≤-trans (Z.≤-reflexive (commute (w j) (c p) (units (x p j) - units (g j))))
        (Z.*-monoˡ-≤-nonNeg (c p) {{nonNegative (nn p pm)}} (support p j pm jn))))

open Compare public using (gap)

module _ (m : ℕ) (c : ℕ → ℤ) (g : ℕ → ℕ) (x : ℕ → ℕ → ℕ) where
  transfer : ∀ n (F w : ℕ → ℤ) →
    (∀ p → p <ₙ m → 0ℤ ≤ c p) →
    (∀ j → j <ₙ n → w (suc j) ≤ w j) → 0ℤ ≤ w n →
    (∀ p j → p <ₙ m → j <ₙ n → w j * (+ x p j - + g j) ≤ F (x p j) - F (g j)) →
    (∀ k → k ≤ₙ n → 0ℤ ≤ gap m c g x (+_) k) → 0ℤ ≤ gap m c g x F n
  transfer = Compare.transfer m c g x (+_)

  geometric : ∀ n B d U →
    (∀ p → p <ₙ m → 0ℤ ≤ c p) →
    (∀ j → j <ₙ n → g (suc j) ≤ₙ g j) →
    (∀ j → j <ₙ n → g j ≤ₙ U) →
    (∀ p j → p <ₙ m → j <ₙ n → x p j ≤ₙ U) →
    (∀ k → k ≤ₙ n → 0ℤ ≤ gap m c g x (+_) k) →
    0ℤ ≤ gap m c g x (Grid.F B d U) n
  geometric n B d U nn desc gu xu = transfer n F (λ j → s (g j)) nn
    (λ j h → monotone _ _ (desc j h) (gu j h)) (+≤+ z≤n)
    (λ p j pm jn → support _ _ (gu j jn) (xu p j pm jn))
    where open Grid B d U
