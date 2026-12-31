{-# OPTIONS --safe --without-K #-}
-- A supporting line on an arbitrary finite geometric grid. Grades are
-- shifted by their common lower endpoint before clearing denominators.
module Arithmetic.GeometricSupport where

open import Data.Nat.Base using (ℕ; zero; suc; _∸_; _^_; z≤n)
  renaming (_+_ to _+ₙ_; _*_ to _*ₙ_; _≤_ to _≤ₙ_; _<_ to _<ₙ_)
import Data.Nat.Properties as N
open import Data.Integer.Base using (ℤ; -_; +_; _+_; _-_; _*_; _≤_; 0ℤ; +≤+)
import Data.Integer.Properties as Z
open import Data.Integer.Tactic.RingSolver using (solve-∀)
import Data.Nat.Tactic.RingSolver as NS
open import Data.Product.Base using (_,_; proj₁; proj₂)
open import Data.Sum.Base using (inj₁; inj₂)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; subst)

private
  -- Sum consecutive differences bounded on one side by a constant.
  add-step : ∀ w i j → w * (j - i) + w ≡ w * ((+ 1 + j) - i)
  add-step = solve-∀

  telescope : ∀ a b c → (b - a) + (c - b) ≡ c - a
  telescope = solve-∀

  reverse : ∀ w i j a b → b - a ≤ w * (j - i) → w * (i - j) ≤ a - b
  reverse w i j a b h = Z.≤-trans (Z.≤-reflexive (neg w i j))
    (Z.≤-trans (Z.neg-mono-≤ h) (Z.≤-reflexive (swap a b)))
    where
    neg : ∀ w i j → w * (i - j) ≡ - (w * (j - i))
    neg = solve-∀
    swap : ∀ a b → - (b - a) ≡ a - b
    swap = solve-∀

module _ (U : ℕ) (F s : ℕ → ℤ)
         (step : ∀ i → i <ₙ U → F (suc i) - F i ≡ s (suc i))
         (mono : ∀ i j → i ≤ₙ j → j ≤ₙ U → s i ≤ s j) where
  private
    bounds : ∀ i j → i ≤ₙ j → j ≤ₙ U → ∀ w →
      (s j ≤ w → F j - F i ≤ w * (+ j - + i)) Data.Product.Base.×
      (w ≤ s i → w * (+ j - + i) ≤ F j - F i)
    bounds i j ij ju w with N.m≤n⇒m<n∨m≡n ij
    ... | inj₂ refl = (λ _ → Z.≤-reflexive eq) , (λ _ → Z.≤-reflexive (sym eq))
      where
      eq : F i - F i ≡ w * (+ i - + i)
      eq = trans (Z.+-inverseʳ (F i)) (sym (trans (cong (w *_) (Z.+-inverseʳ (+ i))) (Z.*-zeroʳ w)))
    bounds i (suc j) ij ju w | inj₁ lt = upper , lower
      where
      ij′ = N.≤-pred lt
      sj = mono j (suc j) (N.n≤1+n j) ju
      prev = bounds i j ij′ (N.<⇒≤ ju) w
      eq : F j - F i + s (suc j) ≡ F (suc j) - F i
      eq = trans (cong (λ r → F j - F i + r) (sym (step j ju))) (telescope (F i) (F j) (F (suc j)))
      upper : s (suc j) ≤ w → F (suc j) - F i ≤ w * (+ suc j - + i)
      upper h = Z.≤-trans (Z.≤-reflexive (sym eq))
        (Z.≤-trans (Z.+-mono-≤ (proj₁ prev (Z.≤-trans sj h)) h) (Z.≤-reflexive (add-step w (+ i) (+ j))))
      lower : w ≤ s i → w * (+ suc j - + i) ≤ F (suc j) - F i
      lower h = Z.≤-trans (Z.≤-reflexive (sym (add-step w (+ i) (+ j))))
        (Z.≤-trans (Z.+-mono-≤ (proj₂ prev h) (Z.≤-trans h (mono i (suc j) ij ju))) (Z.≤-reflexive eq))

  supporting : ∀ i j → i ≤ₙ U → j ≤ₙ U → s i * (+ j - + i) ≤ F j - F i
  supporting i j iu ju with N.≤-total i j
  ... | inj₁ ij = proj₂ (bounds i j ij ju (s i)) Z.≤-refl
  ... | inj₂ ji = reverse (s i) (+ j) (+ i) (F j) (F i) (proj₁ (bounds j i ji iu (s i)) Z.≤-refl)

-- A = B + d. For B > 0, F(j) = A B^U (A/B)^j. The proof
-- also covers d = 0 and needs no division by the common scale.
module Grid (B d U : ℕ) where
  A = B +ₙ d

  W : ℕ → ℕ
  W i = (A ^ i) *ₙ (B ^ (U ∸ i))

  F s : ℕ → ℤ
  F i = + (A *ₙ W i)
  s i = + (d *ₙ W i)

  private
    sub : ∀ i u → i <ₙ u → u ∸ i ≡ suc (u ∸ suc i)
    sub i (suc u) h = N.∸-suc (N.≤-pred h)

    product : ∀ a b x y → a *ₙ (x *ₙ (b *ₙ y)) ≡ b *ₙ ((a *ₙ x) *ₙ y)
    product = NS.solve-∀

    ratio : ∀ i → i <ₙ U → A *ₙ W i ≡ B *ₙ W (suc i)
    ratio i h = trans (cong (λ e → A *ₙ (A ^ i *ₙ B ^ e)) (sub i U h))
      (product A B (A ^ i) (B ^ (U ∸ suc i)))

    increment : ∀ i → i <ₙ U → A *ₙ W (suc i) ≡ d *ₙ W (suc i) +ₙ A *ₙ W i
    increment i h = trans (N.*-distribʳ-+ (W (suc i)) B d)
      (trans (N.+-comm (B *ₙ W (suc i)) (d *ₙ W (suc i)))
        (cong (d *ₙ W (suc i) +ₙ_) (sym (ratio i h))))

    cancel : ∀ a b → (a + b) - b ≡ a
    cancel = solve-∀

    next : ∀ i → i <ₙ U → W i ≤ₙ W (suc i)
    next i h = N.≤-trans (N.≤-reflexive
      (trans (cong (λ e → A ^ i *ₙ B ^ e) (sub i U h))
        (trans (sym (N.*-assoc (A ^ i) B (B ^ (U ∸ suc i))))
          (cong (_*ₙ B ^ (U ∸ suc i)) (N.*-comm (A ^ i) B)))))
      (N.*-monoˡ-≤ (B ^ (U ∸ suc i)) (N.*-monoˡ-≤ (A ^ i) (N.m≤m+n B d)))

    ordered : ∀ i j → i ≤ₙ j → j ≤ₙ U → W i ≤ₙ W j
    ordered i j h l with N.m≤n⇒m<n∨m≡n h
    ... | inj₂ refl = N.≤-refl
    ordered i (suc j) h l | inj₁ k =
      N.≤-trans (ordered i j (N.≤-pred k) (N.<⇒≤ l)) (next j l)

  step : ∀ i → i <ₙ U → F (suc i) - F i ≡ s (suc i)
  step i h = trans (cong (λ a → + a - F i) (increment i h)) (cancel (s (suc i)) (F i))

  F-mono : ∀ i j → i ≤ₙ j → j ≤ₙ U → F i ≤ F j
  F-mono i j h l = +≤+ (N.*-monoʳ-≤ A (ordered i j h l))

  monotone : ∀ i j → i ≤ₙ j → j ≤ₙ U → s i ≤ s j
  monotone i j h l = +≤+ (N.*-monoʳ-≤ d (ordered i j h l))

  support : ∀ i j → i ≤ₙ U → j ≤ₙ U → s i * (+ j - + i) ≤ F j - F i
  support = supporting U F s step monotone
