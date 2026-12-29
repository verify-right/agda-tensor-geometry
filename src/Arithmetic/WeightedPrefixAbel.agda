{-# OPTIONS --safe --without-K #-}
-- Weighted prefix inequality (Abel summation) for integer sequences.
--
-- Let a, b : ℕ → ℤ be increments whose partial sums satisfy Σ_{i<k} b_i ≤ Σ_{i<k} a_i for
-- k ≤ n, and let w be a weight with w_{j+1} ≤ w_j for j < n and w_n ≥ 0. Then
--     Σ_{j<n} w_j · b_j  ≤  Σ_{j<n} w_j · a_j.                                   (`weighted-prefix`)
-- Proof. Put E_k = Σ_{i<k} (a_i − b_i) ≥ 0, so E_0 = 0. By `Arithmetic.ProjectionAbel.projection-abel`
--     Σ_{j<n} w_j (E_{j+1} − E_j) = w_n E_n + Σ_{j<n} (w_j − w_{j+1}) E_{j+1},
-- and every term on the right is nonnegative.
-- Use: with a_k = v_p(d_{k+1}) − v_p(d_k) and b_k = g_{k+1} − l_{k+1} the prefix hypothesis is the
-- bound Σ_{i≤k} (g_i − l_i) ≤ v_p(d_k) for the local profile l; the conclusion holds for every
-- decreasing nonnegative integer weight, in particular for weights ⌊exp(t g_k)⌋ chosen later.
-- Source: Apostol, Mathematical Analysis, 2nd ed., Thm. 8.27 (partial summation).
module Arithmetic.WeightedPrefixAbel where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc) renaming (_<_ to _<ₙ_; _≤_ to _≤ₙ_)
import Data.Nat.Properties as NP
open import Data.Integer.Base using (ℤ; _+_; _*_; _-_; 0ℤ; nonNegative) renaming (_≤_ to _≤ᶻ_)
import Data.Integer.Properties as ZP
open import Data.Integer.Tactic.RingSolver using (solve-∀)
open import Relation.Binary.PropositionalEquality as PE using (_≡_; refl; sym; trans; cong; subst)
open import Finite.SumZ using (sumZ; sumZ-cong; sumZ-sub)
open import Finite.SumZOrder using (sumZ-nonneg)
open import Arithmetic.ProjectionAbel using (projection-abel)

module _ (w a b : ℕ → ℤ) (n : ℕ)
  (desc : ∀ j → j <ₙ n → w (suc j) ≤ᶻ w j) (wn : 0ℤ ≤ᶻ w n)
  (pre : ∀ k → k ≤ₙ n → sumZ k b ≤ᶻ sumZ k a) where

  private
    E : ℕ → ℤ
    E k = sumZ k a - sumZ k b

    E-step : ∀ j → E (suc j) - E j ≡ a j - b j
    E-step j = ring (sumZ j a) (a j) (sumZ j b) (b j)
      where ring : ∀ s x t y → ((s + x) - (t + y)) - (s - t) ≡ x - y
            ring = solve-∀

    E≥ : ∀ k → k ≤ₙ n → 0ℤ ≤ᶻ E k
    E≥ k k≤n = ZP.i≤j⇒0≤j-i (pre k k≤n)

    abel-eq : sumZ n (λ j → w j * (E (suc j) - E j)) ≡ w n * E n + sumZ n (λ j → (w j - w (suc j)) * E (suc j))
    abel-eq = projection-abel w E refl n

    nn-mul : ∀ {x y} → 0ℤ ≤ᶻ x → 0ℤ ≤ᶻ y → 0ℤ ≤ᶻ x * y
    nn-mul {x} {y} 0≤x 0≤y = subst (_≤ᶻ x * y) (ZP.*-zeroˡ y)
      (ZP.*-monoʳ-≤-nonNeg y {{nonNegative 0≤y}} 0≤x)

    tail≥ : 0ℤ ≤ᶻ sumZ n (λ j → (w j - w (suc j)) * E (suc j))
    tail≥ = sumZ-nonneg n _ (λ j j<n → nn-mul (ZP.i≤j⇒0≤j-i (desc j j<n)) (E≥ (suc j) j<n))

    split : sumZ n (λ j → w j * (E (suc j) - E j)) ≡ sumZ n (λ j → w j * a j) - sumZ n (λ j → w j * b j)
    split = trans (sumZ-cong n (λ j _ → trans (cong (w j *_) (E-step j)) (dist (w j) (a j) (b j))))
                  (sumZ-sub n (λ j → w j * a j) (λ j → w j * b j))
      where dist : ∀ x y z → x * (y - z) ≡ x * y - x * z
            dist = solve-∀

    nonneg : 0ℤ ≤ᶻ sumZ n (λ j → w j * a j) - sumZ n (λ j → w j * b j)
    nonneg = subst (0ℤ ≤ᶻ_) (trans (sym abel-eq) split)
      (ZP.≤-trans (ZP.≤-reflexive (sym (ZP.+-identityˡ 0ℤ)))
        (ZP.+-mono-≤ (nn-mul wn (E≥ n NP.≤-refl)) tail≥))

  weighted-prefix : sumZ n (λ j → w j * b j) ≤ᶻ sumZ n (λ j → w j * a j)
  weighted-prefix = ZP.0≤i-j⇒j≤i nonneg
