{-# OPTIONS --safe --without-K #-}
-- Height is not an admissible functional.
--
-- Take the one-dimensional graded algebra  Pow n = ℤ,  ⊞ = +, ⊗ = *, • = *, and the
-- height  H(x) = |x|.  Then (i) subadditivity and (ii) multiplicativity hold, and so does
-- the permutation law, but the two laws that distinguish an admissible functional from
-- a size function fail, with explicit witnesses:
--
--   not-scale  (iv) fails: H(2 • 1) = 2 ≠ 1 = H(1).             Height depends on the scalar.
--   not-bdd    (v)  fails: for every B, H(B + 1) > B.             Height is unbounded.
--
-- Hence the closure arguments for admissible functionals (`Tensor.CertificateTransfer`,
-- elimination of scalars) do not apply to height-sensitive observations such as the
-- numerator height of a rational coefficient.  The same holds for the numerator height of
-- reduced rationals: H(2/1 · 1) = 2 ≠ 1.
--
-- A second example from the literature, not formalised here because its values are not
-- natural numbers: F_n(x) = |x|₃ (3-adic absolute value) on ℚ is subadditive,
-- submultiplicative and permutation invariant, but is neither scale invariant (|3|₃ = 1/3)
-- nor bounded at n = 1 (|3⁻ᵏ|₃ = 3ᵏ).  For A = {2⁻ᵐ : m ≥ 0} every element has |·|₃ = 1,
-- so the rate of every element of A is 1, yet A is Zariski dense in ℚ and the rate of
-- 1/3 is 3.  So "rate ≤ r" is not a Zariski-closed condition without the hypotheses
-- (iv) and (v).  This example does not isolate scalar invariance alone: it breaks
-- both (iv) and (v).
module Tensor.AdmissibleHeightExample where

open import Data.Integer.Base using (ℤ; +_; _+_; _*_; ∣_∣)
open import Data.Integer.Properties using (∣i+j∣≤∣i∣+∣j∣; ∣i*j∣≡∣i∣*∣j∣)
open import Data.Nat.Base as ℕ using (ℕ; suc; _≤_)
open import Data.Nat.Properties using (1+n≰n)
open import Data.Product.Base using (∃; _,_)
open import Data.Empty using (⊥)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Relation.Nullary.Negation.Core using (¬_)

-- (i) and (ii) hold.
height-add : ∀ x y → ∣ x + y ∣ ≤ ∣ x ∣ ℕ.+ ∣ y ∣
height-add = ∣i+j∣≤∣i∣+∣j∣

height-mul : ∀ x y → ∣ x * y ∣ ≡ ∣ x ∣ ℕ.* ∣ y ∣
height-mul = ∣i*j∣≡∣i∣*∣j∣

-- (iv) fails: scaling 1 by the nonzero scalar 2 changes the height from 1 to 2.
not-scale : ¬ (∀ (α x : ℤ) → ¬ (α ≡ + 0) → ∣ α * x ∣ ≡ ∣ x ∣)
not-scale h = absurd (h (+ 2) (+ 1) (λ ()))
  where
  absurd : 2 ≡ 1 → ⊥
  absurd ()

-- (v) fails: no bound B dominates the height.
not-bdd : ∀ B → ∃ λ (x : ℤ) → ¬ (∣ x ∣ ≤ B)
not-bdd B = + suc B , 1+n≰n
