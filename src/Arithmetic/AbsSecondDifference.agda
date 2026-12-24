{-# OPTIONS --safe --without-K #-}
-- Rational absolute-value lemmas used for second differences of |·|.
--
-- |κ+y| + |κ−y| = 2|κ| whenever |y| ≤ |κ|: |·| is affine on [−|κ|, |κ|] around κ.
module Arithmetic.AbsSecondDifference where

open import Data.Rational.Base using (ℚ; ∣_∣; _+_; _*_; -_; 0ℚ; _≤_)
open import Data.Rational.Tactic.RingSolver using (solve-∀)
import Data.Rational.Properties as Q
open import Data.Sum.Base using (inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂)

private
  inv : ∀ y → - (- y) ≡ y
  inv = solve-∀

y≤∣y∣ : ∀ y → y ≤ ∣ y ∣
y≤∣y∣ y with Q.∣p∣≡p∨∣p∣≡-p y
... | inj₁ eq = Q.≤-reflexive (sym eq)
... | inj₂ eq = Q.≤-trans y≤0 (Q.≤-trans (Q.≤-refl {0ℚ}) 0≤-y→∣y∣)
  where
    0≤-y : 0ℚ ≤ - y
    0≤-y = Q.≤-trans (Q.0≤∣p∣ y) (Q.≤-reflexive eq)
    y≤0 : y ≤ 0ℚ
    y≤0 = Q.≤-trans (Q.≤-reflexive (sym (inv y))) (Q.neg-antimono-≤ 0≤-y)
    0≤-y→∣y∣ : 0ℚ ≤ ∣ y ∣
    0≤-y→∣y∣ = Q.0≤∣p∣ y

-y≤∣y∣ : ∀ y → - y ≤ ∣ y ∣
-y≤∣y∣ y = Q.≤-trans (y≤∣y∣ (- y)) (Q.≤-reflexive (Q.∣-p∣≡∣p∣ y))

private
  sumκ : ∀ k y → (k + y) + (k + (- y)) ≡ k + k
  sumκ = solve-∀

  flip : ∀ k y → (- k) + y ≡ - (k + (- y))
  flip = solve-∀

  flip′ : ∀ k y → (- k) + (- y) ≡ - (k + y)
  flip′ = solve-∀

-- The case 0 ≤ κ.
abs-sum-nonneg : ∀ k y → 0ℚ ≤ k → ∣ y ∣ ≤ k → ∣ k + y ∣ + ∣ k + (- y) ∣ ≡ k + k
abs-sum-nonneg k y 0≤k ∣y∣≤k = trans (cong₂ _+_ (Q.0≤p⇒∣p∣≡p 0≤k+y) (Q.0≤p⇒∣p∣≡p 0≤k-y)) (sumκ k y)
  where
    0≤k+y : 0ℚ ≤ k + y
    0≤k+y = Q.≤-trans (Q.≤-reflexive (sym (Q.+-inverseˡ y)))
              (Q.+-monoˡ-≤ y (Q.≤-trans (-y≤∣y∣ y) ∣y∣≤k))
    0≤k-y : 0ℚ ≤ k + (- y)
    0≤k-y = Q.≤-trans (Q.≤-reflexive (sym (Q.+-inverseʳ y)))
              (Q.+-monoˡ-≤ (- y) (Q.≤-trans (y≤∣y∣ y) ∣y∣≤k))

abs-sum : ∀ k y → ∣ y ∣ ≤ ∣ k ∣ → ∣ k + y ∣ + ∣ k + (- y) ∣ ≡ ∣ k ∣ + ∣ k ∣
abs-sum k y h with Q.∣p∣≡p∨∣p∣≡-p k
... | inj₁ eq = trans (abs-sum-nonneg k y (Q.∣p∣≡p⇒0≤p eq) (Q.≤-trans h (Q.≤-reflexive eq)))
                      (cong₂ _+_ (sym eq) (sym eq))
... | inj₂ eq = trans step (cong₂ _+_ (sym eq) (sym eq))
  where
    0≤-k : 0ℚ ≤ - k
    0≤-k = Q.≤-trans (Q.0≤∣p∣ k) (Q.≤-reflexive eq)
    main : ∣ (- k) + y ∣ + ∣ (- k) + (- y) ∣ ≡ (- k) + (- k)
    main = abs-sum-nonneg (- k) y 0≤-k (Q.≤-trans h (Q.≤-reflexive eq))
    e1 : ∣ k + y ∣ ≡ ∣ (- k) + (- y) ∣
    e1 = trans (sym (Q.∣-p∣≡∣p∣ (k + y))) (cong ∣_∣ (sym (flip′ k y)))
    e2 : ∣ k + (- y) ∣ ≡ ∣ (- k) + y ∣
    e2 = trans (sym (Q.∣-p∣≡∣p∣ (k + (- y)))) (cong ∣_∣ (sym (flip k y)))
    step : ∣ k + y ∣ + ∣ k + (- y) ∣ ≡ - k + - k
    step = trans (cong₂ _+_ e1 e2) (trans (Q.+-comm ∣ (- k) + (- y) ∣ ∣ (- k) + y ∣) main)
