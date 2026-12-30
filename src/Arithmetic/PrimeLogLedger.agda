{-# OPTIONS --safe --without-K #-}
-- A single denominator L gives lower and upper binary logarithm weights
-- for all listed primes. Distinctness is used only in the product bound.
-- List version of the power estimate in Arithmetic.LogConeBounds.Pr-below.
module Arithmetic.PrimeLogLedger where

open import Data.Nat.Base using (ℕ; suc; zero; _+_; _*_; _^_; _≤_; _<_; s≤s; z≤n)
open import Data.Nat.Logarithm using (⌊log₂_⌋; ⌊log₂⌋-mono-≤; ⌊log₂[2^n]⌋≡n; 2^⌊log₂n⌋≤n)
import Data.Nat.Properties as N
open import Data.Integer.Base using (ℤ; ∣_∣; 0ℤ)
open import Data.List.Base using (List; []; _∷_)
import Data.List.Relation.Unary.All as All
open import Data.List.Relation.Unary.Unique.Propositional using (Unique)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; _≢_; sym; trans; cong; subst₂)
open import Arithmetic.PrimeBudget using (Primes; base; budget)
open import Arithmetic.PrimeBudgetBound using (chebyshev)
open import Arithmetic.WeightedMinorMatrixBridge using (vp; vp-div)

-- q denotes the place with norm q+2, as in Arithmetic.PrimeBudget.
ord : ℕ → ℤ → ℕ
ord q d = vp (base q) ∣ d ∣

weight : ℕ → ℕ → ℕ
weight L q = ⌊log₂ base q ^ L ⌋

reflect : ∀ {i j} → 2 ^ i ≤ 2 ^ j → i ≤ j
reflect {i} {j} le = subst₂ _≤_ (⌊log₂[2^n]⌋≡n i) (⌊log₂[2^n]⌋≡n j) (⌊log₂⌋-mono-≤ le)

lower : ∀ L q → 2 ^ weight L q ≤ base q ^ L
lower L q = 2^⌊log₂n⌋≤n (base q ^ L) {{N.m^n≢0 (base q) L}}

upper : ∀ L q → base q ^ L < 2 ^ suc (weight L q)
upper L q = N.≰⇒> λ le → N.1+n≰n (N.≤-trans
  (N.≤-reflexive (sym (⌊log₂[2^n]⌋≡n (suc (weight L q))))) (⌊log₂⌋-mono-≤ le))

positive : ∀ L q → L ≤ weight L q
positive L q = N.≤-trans (N.≤-reflexive (sym (⌊log₂[2^n]⌋≡n L)))
  (⌊log₂⌋-mono-≤ (N.^-monoˡ-≤ L (s≤s (s≤s z≤n))))

expense : ℕ → List ℕ → ℤ → ℕ
expense L [] d = 0
expense L (q ∷ qs) d = weight L q * ord q d + expense L qs d

private
  one : ∀ L q e → 2 ^ (weight L q * e) ≤ (base q ^ e) ^ L
  one L q e = N.≤-trans (N.≤-reflexive (sym (N.^-*-assoc 2 (weight L q) e)))
    (N.≤-trans (N.^-monoˡ-≤ e (lower L q))
      (N.≤-reflexive (trans (N.^-*-assoc (base q) L e)
        (trans (cong (base q ^_) (N.*-comm L e)) (sym (N.^-*-assoc (base q) e L))))))

  listed : ∀ L qs d → 2 ^ expense L qs d ≤ budget (λ q → ord q d) qs ^ L
  listed L [] d = N.≤-reflexive (sym (N.^-zeroˡ L))
  listed L (q ∷ qs) d =
    N.≤-trans (N.≤-reflexive (N.^-distribˡ-+-* 2 (weight L q * ord q d) (expense L qs d)))
      (N.≤-trans (N.*-mono-≤ (one L q (ord q d)) (listed L qs d))
        (N.≤-reflexive (sym (N.^-distribʳ-* L (base q ^ ord q d) (budget (λ p → ord p d) qs)))))

-- Integer product formula at any subset of places, with no factorization
-- or logarithm of the archimedean norm required from the caller.
product-bound : ∀ L {qs} → Primes qs → Unique qs → ∀ d → d ≢ 0ℤ →
  2 ^ expense L qs d ≤ ∣ d ∣ ^ L
product-bound L {qs} ps us d ne = N.≤-trans (listed L qs d) (N.^-monoˡ-≤ L
  (chebyshev (λ q → ord q d) ne ps us (All.map (λ {q} _ → vp-div (base q) ∣ d ∣) ps)))
