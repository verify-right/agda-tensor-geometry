{-# OPTIONS --safe --without-K #-}
-- Evaluate a single optimizing minor in all the perturbed problems.
-- t is the valuation penalty and δ the size of the row perturbation.
-- The result has no division, so it remains valid at either zero scale.
module Arithmetic.PrimeProfileLoss where

open import Data.Nat.Base using (ℕ; zero; suc; z≤n)
  renaming (_+_ to _+ₙ_; _*_ to _*ₙ_; _≤_ to _≤ₙ_; _<_ to _<ₙ_)
import Data.Nat.Properties as N
open import Data.List.Base using (List; []; _∷_)
open import Data.Integer.Base using (ℤ; +_; -_; _+_; _-_; _*_; _≤_; 0ℤ; +≤+)
import Data.Integer.Properties as Z
open import Data.Integer.Tactic.RingSolver using (solve-∀)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; cong₂)
open import Arithmetic.PrimeLogLedger using (expense; ord; weight)

loss : (ℕ → ℕ) → List ℕ → ℤ → (ℕ → ℤ) → ℤ
loss w [] z p = 0ℤ
loss w (q ∷ qs) z p = + w q * (z - p q) + loss w qs z p

-- z, b and a are the base, row-perturbed and column-perturbed values.
credit : ℕ → ℕ → ℤ → ℤ → ℤ → ℤ
credit t δ z b a = + t * (b - z) + + (δ *ₙ t) * (a - z)

private
  remove : ∀ z x y → z + x ≤ y → x ≤ y - z
  remove z x y le = Z.≤-trans (Z.≤-reflexive (sym (eq z x))) (Z.+-monoˡ-≤ (- z) le)
    where
    eq : ∀ z x → z + x - z ≡ x
    eq = solve-∀

  reverse : ∀ z x y → z - x ≤ y → z - y ≤ x
  reverse z x y le = Z.≤-trans (Z.+-monoʳ-≤ z (Z.neg-mono-≤ le)) (Z.≤-reflexive (eq z x))
    where
    eq : ∀ z x → z - (z - x) ≡ x
    eq = solve-∀

  pay : ∀ t δ h c → + δ * (+ t * (h + c)) ≡ + t * (+ δ * h) + + (δ *ₙ t) * c
  pay t δ h c = trans (eq (+ t) (+ δ) h c)
    (cong (λ u → + t * (+ δ * h) + u * c) (sym (Z.pos-* δ t)))
    where
    eq : ∀ t δ h c → δ * (t * (h + c)) ≡ t * (δ * h) + (δ * t) * c
    eq = solve-∀

-- One local constraint for this minor at every place bounds the total
-- deficit. No relation between the optimizers at different places is used.
loss-bound : ∀ L qs t z p d →
  (∀ q → z - + (t *ₙ ord q d) ≤ p q) →
  loss (weight L) qs z p ≤ + t * + expense L qs d
loss-bound L [] t z p d lo = Z.≤-reflexive (sym (Z.*-zeroʳ (+ t)))
loss-bound L (q ∷ qs) t z p d lo = Z.≤-trans (Z.+-mono-≤
  (Z.*-monoˡ-≤-nonNeg (+ w) (reverse z (+ (t *ₙ e)) (p q) (lo q)))
  (loss-bound L qs t z p d lo)) (Z.≤-reflexive eq)
  where
  w = weight L q
  e = ord q d
  r = expense L qs d
  shuffle : ∀ t w e r → w * (t * e) + t * r ≡ t * (w * e + r)
  shuffle = solve-∀
  eq : + w * + (t *ₙ e) + + t * + r ≡ + t * + (w *ₙ e +ₙ r)
  eq = trans (cong (λ a → + w * a + + t * + r) (Z.pos-* t e))
    (trans (shuffle (+ t) (+ w) (+ e) (+ r)) (cong (+ t *_)
      (trans (cong (_+ + r) (sym (Z.pos-* w e))) (sym (Z.pos-+ (w *ₙ e) r)))))

minor-comparison : ∀ L qs t δ z b a p h c d →
  + expense L qs d ≤ h + c →
  z + + δ * h ≤ b → z + c ≤ a →
  (∀ q → z - + (t *ₙ ord q d) ≤ p q) →
  + δ * loss (weight L) qs z p ≤ credit t δ z b a
minor-comparison L qs t δ z b a p h c d budget row col local =
  Z.≤-trans (Z.*-monoˡ-≤-nonNeg (+ δ) (Z.≤-trans
    (loss-bound L qs t z p d local) (Z.*-monoˡ-≤-nonNeg (+ t) budget)))
    (Z.≤-trans (Z.≤-reflexive (pay t δ h c))
      (Z.+-mono-≤ (Z.*-monoˡ-≤-nonNeg (+ t) (remove z (+ δ * h) b row))
                  (Z.*-monoˡ-≤-nonNeg (+ (δ *ₙ t)) (remove z c a col))))
