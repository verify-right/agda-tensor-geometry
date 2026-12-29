{-# OPTIONS --safe --without-K #-}
-- Prefix bound for a local profile, from a step bound and a lower bound.
--
-- Let D_k be the best score of a k-minor (D_0 = 0), g_k the greedy score of the k-th column and
-- V_k the valuation of the k-th determinantal divisor of the greedy prefix. Assume
--     D_{k+1} ≤ D_k + g_k          (step: `Arithmetic.PrefixValuationBound.Descent.descend`)
--     Σ_{i<k} g_i − V_k ≤ D_k      (lower: the greedy prefix minor of least valuation)
-- and put l_k = D_{k+1} − D_k. Then
--     l_k ≤ g_k,   0 ≤ Σ_{i<k} (g_i − l_i) ≤ V_k.                         (`prefix-bound`)
-- Consequently for every decreasing nonnegative integer weight w, Σ w_j l_j ≤ Σ w_j g_j and
-- Σ w_j (g_j − l_j) ≤ Σ w_j (V_{j+1} − V_j)  (`weighted-profile`, via `weighted-prefix`).
-- Proof. Σ_{i<k} l_i = D_k − D_0 telescopes; the bounds are the step and lower hypotheses.
-- Source: this is the finite-prefix form of Murota, Discrete Convex Analysis, §5.2 valuated greedy.
module Arithmetic.PrefixProfileBound where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc) renaming (_≤_ to _≤ₙ_; _<_ to _<ₙ_)
open import Data.Product.Base using (_×_; _,_)
open import Data.Integer.Base as ℤ using (ℤ; _+_; _*_; _-_; 0ℤ) renaming (_≤_ to _≤ᶻ_)
import Data.Nat.Properties as NP
import Data.Integer.Properties as ZP
open import Data.Integer.Tactic.RingSolver using (solve-∀)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; subst; subst₂)
open import Finite.SumZ using (sumZ; sumZ-cong; sumZ-sub)
open import Arithmetic.WeightedPrefixAbel using (weighted-prefix)

-- a − b ≤ c implies a − c ≤ b.
flip≤ : ∀ {a b c : ℤ} → a - b ≤ᶻ c → a - c ≤ᶻ b
flip≤ {a} {b} {c} h = ZP.≤-trans (ZP.+-monoˡ-≤ (ℤ.- c) (ZP.≤-trans (ZP.≤-reflexive (r1 a b))
    (ZP.+-monoˡ-≤ b h)))
  (ZP.≤-reflexive (r2 b c))
  where r1 : ∀ a b → a ≡ (a - b) + b
        r1 = solve-∀
        r2 : ∀ b c → (c + b) - c ≡ b
        r2 = solve-∀

module _ (N : ℕ) (D g V : ℕ → ℤ) (D0 : D 0 ≡ 0ℤ) (V0 : V 0 ≡ 0ℤ)
  (step : ∀ k → k <ₙ N → D (suc k) ≤ᶻ D k + g k)
  (lower : ∀ k → k ≤ₙ N → sumZ k g - V k ≤ᶻ D k) where

  l : ℕ → ℤ
  l k = D (suc k) - D k

  l≤g : ∀ k → k <ₙ N → l k ≤ᶻ g k
  l≤g k k<N = ZP.≤-trans (ZP.+-monoˡ-≤ (ℤ.- D k) (step k k<N)) (ZP.≤-reflexive (r (D k) (g k)))
    where r : ∀ a b → (a + b) - a ≡ b
          r = solve-∀

  telescope : ∀ k → sumZ k l ≡ D k
  telescope zero = sym D0
  telescope (suc k) = trans (cong (_+ l k) (telescope k)) (alg (D k) (D (suc k)))
    where alg : ∀ a b → a + (b - a) ≡ b
          alg = solve-∀

  D≤Σg : ∀ k → k ≤ₙ N → D k ≤ᶻ sumZ k g
  D≤Σg zero _ = ZP.≤-reflexive D0
  D≤Σg (suc k) k<N = ZP.≤-trans (step k k<N) (ZP.+-monoˡ-≤ (g k) (D≤Σg k (NP.<⇒≤ k<N)))

  prefix-bound : ∀ k → k ≤ₙ N → (sumZ k l ≤ᶻ sumZ k g) × (sumZ k g - sumZ k l ≤ᶻ V k)
  prefix-bound k k≤N = subst (_≤ᶻ sumZ k g) (sym (telescope k)) (D≤Σg k k≤N) ,
    subst (λ z → sumZ k g - z ≤ᶻ V k) (sym (telescope k)) (flip≤ {sumZ k g} {V k} {D k} (lower k k≤N))

  -- Weighted consequences for decreasing nonnegative integer weights.
  module _ (w : ℕ → ℤ) (n : ℕ) (n≤N : n ≤ₙ N) (desc : ∀ j → j <ₙ n → w (suc j) ≤ᶻ w j) (wn : 0ℤ ≤ᶻ w n) where

    weighted-lower : sumZ n (λ j → w j * l j) ≤ᶻ sumZ n (λ j → w j * g j)
    weighted-lower = weighted-prefix w g l n desc wn (λ k k≤n → proj₁ (prefix-bound k (NP.≤-trans k≤n n≤N)))
      where open import Data.Product.Base using (proj₁)

    weighted-upper : sumZ n (λ j → w j * (g j - l j)) ≤ᶻ sumZ n (λ j → w j * (V (suc j) - V j))
    weighted-upper = weighted-prefix w (λ j → V (suc j) - V j) (λ j → g j - l j) n desc wn pre
      where
        open import Data.Product.Base using (proj₂)
        tele : ∀ k → sumZ k (λ j → V (suc j) - V j) ≡ V k
        tele zero = sym V0
        tele (suc k) = trans (cong (_+ (V (suc k) - V k)) (tele k)) (alg (V k) (V (suc k)))
          where alg : ∀ a b → a + (b - a) ≡ b
                alg = solve-∀
        pre : ∀ k → k ≤ₙ n → sumZ k (λ j → g j - l j) ≤ᶻ sumZ k (λ j → V (suc j) - V j)
        pre k k≤n = subst₂ _≤ᶻ_ (sym (sumZ-sub k g l)) (sym (tele k)) (proj₂ (prefix-bound k (NP.≤-trans k≤n n≤N)))
