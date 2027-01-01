{-# OPTIONS --safe --without-K #-}
-- Summing the product-loss inequality over the samples of a finite law.
--
-- `PrimeProfileLoss.loss w qs z p` = Σ_q w_q (z − p_q) and `credit t δ z b a` = t(b − z) + δt(a − z) are additive in
-- all their value arguments (`loss-+`, `credit-+`). Hence, if each sample s of a finite list satisfies
--     δ · loss(z_s, p_s) ≤ credit(z_s, b_s, a_s),
-- so does the sum over the samples (`summed`). A law with rational probabilities is a list with multiplicities,
-- so the sum is N times its expectation.
module Arithmetic.SampledResponse where

open import Data.Nat.Base using (ℕ; zero; suc) renaming (_*_ to _*ₙ_)
open import Data.Fin.Base using (Fin)
import Data.Fin.Base as F
open import Data.List.Base using (List; []; _∷_)
open import Data.Integer.Base using (ℤ; +_; -_; _+_; _-_; _*_; _≤_; 0ℤ)
import Data.Integer.Properties as Z
open import Data.Integer.Tactic.RingSolver using (solve-∀)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; cong₂)
open import Arithmetic.PrefixValuationBound using (wsum)
open import Arithmetic.PrimeProfileLoss using (loss; credit)

private
  step : ∀ w z₁ z₂ y₁ y₂ l₁ l₂ → w * ((z₁ + z₂) - (y₁ + y₂)) + (l₁ + l₂) ≡ (w * (z₁ - y₁) + l₁) + (w * (z₂ - y₂) + l₂)
  step = solve-∀

  cstep : ∀ t s z₁ z₂ b₁ b₂ a₁ a₂ →
    t * ((b₁ + b₂) - (z₁ + z₂)) + s * ((a₁ + a₂) - (z₁ + z₂)) ≡ (t * (b₁ - z₁) + s * (a₁ - z₁)) + (t * (b₂ - z₂) + s * (a₂ - z₂))
  cstep = solve-∀

  zero-term : ∀ w → w * (0ℤ - 0ℤ) + 0ℤ ≡ 0ℤ
  zero-term = solve-∀

  czero : ∀ t s → t * (0ℤ - 0ℤ) + s * (0ℤ - 0ℤ) ≡ 0ℤ
  czero = solve-∀

loss-+ : ∀ w qs z₁ z₂ p₁ p₂ → loss w qs (z₁ + z₂) (λ q → p₁ q + p₂ q) ≡ loss w qs z₁ p₁ + loss w qs z₂ p₂
loss-+ w [] z₁ z₂ p₁ p₂ = refl
loss-+ w (q ∷ qs) z₁ z₂ p₁ p₂ = trans (cong (λ l → + w q * ((z₁ + z₂) - (p₁ q + p₂ q)) + l) (loss-+ w qs z₁ z₂ p₁ p₂))
  (step (+ w q) z₁ z₂ (p₁ q) (p₂ q) (loss w qs z₁ p₁) (loss w qs z₂ p₂))

loss-0 : ∀ w qs → loss w qs 0ℤ (λ _ → 0ℤ) ≡ 0ℤ
loss-0 w [] = refl
loss-0 w (q ∷ qs) = trans (cong (λ l → + w q * (0ℤ - 0ℤ) + l) (loss-0 w qs)) (zero-term (+ w q))

credit-+ : ∀ t δ z₁ z₂ b₁ b₂ a₁ a₂ → credit t δ (z₁ + z₂) (b₁ + b₂) (a₁ + a₂) ≡ credit t δ z₁ b₁ a₁ + credit t δ z₂ b₂ a₂
credit-+ t δ = cstep (+ t) (+ (δ *ₙ t))

credit-0 : ∀ t δ → credit t δ 0ℤ 0ℤ 0ℤ ≡ 0ℤ
credit-0 t δ = czero (+ t) (+ (δ *ₙ t))

summed : ∀ (w : ℕ → ℕ) (qs : List ℕ) (t δ : ℕ) {N} (z b a : Fin N → ℤ) (p : Fin N → ℕ → ℤ) →
  (∀ s → + δ * loss w qs (z s) (p s) ≤ credit t δ (z s) (b s) (a s)) →
  + δ * loss w qs (wsum z) (λ q → wsum (λ s → p s q)) ≤ credit t δ (wsum z) (wsum b) (wsum a)
summed w qs t δ {zero} z b a p h = Z.≤-reflexive (trans (cong (+ δ *_) (loss-0 w qs))
  (trans (Z.*-zeroʳ (+ δ)) (sym (credit-0 t δ))))
summed w qs t δ {suc N} z b a p h = Z.≤-trans (Z.≤-reflexive lhs)
  (Z.≤-trans (Z.+-mono-≤ (h F.zero) (summed w qs t δ (λ s → z (F.suc s)) (λ s → b (F.suc s)) (λ s → a (F.suc s))
    (λ s → p (F.suc s)) (λ s → h (F.suc s))))
    (Z.≤-reflexive (sym (credit-+ t δ (z F.zero) _ (b F.zero) _ (a F.zero) _))))
  where
  lhs : + δ * loss w qs (z F.zero + wsum (λ s → z (F.suc s))) (λ q → p F.zero q + wsum (λ s → p (F.suc s) q))
      ≡ + δ * loss w qs (z F.zero) (p F.zero) + + δ * loss w qs (wsum (λ s → z (F.suc s))) (λ q → wsum (λ s → p (F.suc s) q))
  lhs = trans (cong (+ δ *_) (loss-+ w qs (z F.zero) _ (p F.zero) (λ q → wsum (λ s → p (F.suc s) q))))
    (Z.*-distribˡ-+ (+ δ) _ _)
