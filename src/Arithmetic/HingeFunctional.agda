{-# OPTIONS --safe --without-K #-}
-- Transfer of hinge comparison to nonnegative hinge combinations.
--
-- Statement. Let λ, μ : ℕ → ℤ be nonincreasing with prefix sums Σ_{i<k} μ_i ≤ Σ_{i<k} λ_i for k ≤ r.
--   * `hinge-dominates`: Σ_{i<r}(μ_i − h)₊ ≤ Σ_{i<r}(λ_i − h)₊ for every integer h.
--   * `transfer`: for Φ(x) = c + Σ_s w_s (x − h_s)₊ with natural weights w_s,
--       Σ_{i<r} Φ(μ_i) ≤ Σ_{i<r} Φ(λ_i).
-- Proof. For μ nonincreasing, the hinge sum is attained at some prefix (`HingeComparison.attained`), and that
-- prefix is dominated by `hinge-compare`. The second claim sums the first over the terms of Φ (`sumZ-add`,
-- `sumZ-scale`), the constant c contributing r·c on both sides.
-- Use. exp(t·x) restricted to a finite set of profile values agrees with such a Φ (constant extension to the left,
-- last secant to the right, increasing slopes), so exponential-rank comparisons N_t(μ) ≤ N_t(λ) follow from
-- the hinge comparisons. The interpolation of exp is not formalised; `transfer` covers every rational or integer
-- nonnegative hinge functional.
module Arithmetic.HingeFunctional where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc)
open import Data.Integer.Base as ℤ using (ℤ; +_; _+_; _*_; _-_; _≤_)
import Data.Integer.Properties as ZP
open import Data.List.Base using (List; []; _∷_)
open import Data.Product.Base using (_×_; _,_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong)
open import Finite.SumZ using (sumZ; sumZ-add; sumZ-scale; sumZ-sub; sumZ-cong)
open import Arithmetic.HingeComparison using (pos; hinge; partial; attained; partial≤hinge; hinge-compare)

module _ (lam mu : ℕ → ℤ) (declam : ∀ {i j} → i ℕ.≤ j → lam j ≤ lam i) (decmu : ∀ {i j} → i ℕ.≤ j → mu j ≤ mu i)
  (r : ℕ) (dom : ∀ k → k ℕ.≤ r → sumZ k mu ≤ sumZ k lam) where

  hinge-dominates : ∀ h → hinge mu h decmu r ≤ hinge lam h declam r
  hinge-dominates h with attained mu h decmu r
  ... | k , k≤r , hk = ZP.≤-trans hk (ZP.≤-trans (ZP.≤-reflexive (sumZ-sub k mu (λ _ → h)))
    (hinge-compare lam h declam r (λ j → sumZ j mu) dom k k≤r))

-- Φ(x) = c + Σ_s w_s (x − h_s)₊.
Phi : ℤ → List (ℕ × ℤ) → ℤ → ℤ
Phi c [] x = c
Phi c ((w , h) ∷ ws) x = Phi c ws x + (+ w) * pos (x - h)

module _ (lam mu : ℕ → ℤ) (r : ℕ) (cmp : ∀ h → sumZ r (λ i → pos (mu i - h)) ≤ sumZ r (λ i → pos (lam i - h))) where

  scale : ∀ w {a b : ℤ} → a ≤ b → (+ w) * a ≤ (+ w) * b
  scale w {a} {b} a≤b = ZP.*-monoˡ-≤-nonNeg (+ w) a≤b

  transfer : ∀ c ws → sumZ r (λ i → Phi c ws (mu i)) ≤ sumZ r (λ i → Phi c ws (lam i))
  transfer c [] = ZP.≤-refl
  transfer c ((w , h) ∷ ws) = ZP.≤-trans (ZP.≤-reflexive (trans (sumZ-add r (λ i → Phi c ws (mu i)) (λ i → (+ w) * pos (mu i - h)))
      (cong (λ t → sumZ r (λ i → Phi c ws (mu i)) + t) (sumZ-scale r (+ w) (λ i → pos (mu i - h))))))
    (ZP.≤-trans (ZP.+-mono-≤ (transfer c ws) (scale w (cmp h)))
      (ZP.≤-reflexive (sym (trans (sumZ-add r (λ i → Phi c ws (lam i)) (λ i → (+ w) * pos (lam i - h)))
        (cong (λ t → sumZ r (λ i → Phi c ws (lam i)) + t) (sumZ-scale r (+ w) (λ i → pos (lam i - h))))))))
