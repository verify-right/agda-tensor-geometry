{-# OPTIONS --safe --without-K #-}
-- The weighted increment sum of Abel summation is insensitive to how the
-- prefix sequence is extended across "plateaus" of a nonincreasing score.
--
-- For a nonincreasing g : ℕ → ℤ (g (j+1) ≤ g j for all j) and two prefix
-- sequences E, E′ : ℕ → ℤ with E 0 ≡ E′ 0 ≡ 0, if E n ≡ E′ n and E, E′ agree
-- at every index right after a strict drop of g below n, then
--   Σ_{j<n} g j · (E (j+1) − E j) ≡ Σ_{j<n} g j · (E′ (j+1) − E′ j).
--
-- This sharpens `Arithmetic.ProjectionAbel.projection-abel`: ties of g, where
-- g (j+1) ≡ g j, contribute nothing to the Abel-summation correction term, so
-- the two prefix sequences may disagree freely at those indices without
-- changing the weighted sum. The proof applies `projection-abel` to (g,E,n)
-- and to (g,E′,n) and compares their right-hand sides term by term: at each
-- index j < n, either g has a tie there (the correction coefficient
-- g j − g (j+1) vanishes, so the term is 0 regardless of E, E′) or g has a
-- strict drop there (the hypothesis supplies E (j+1) ≡ E′ (j+1) directly).
--
-- Reference for the underlying identity: T. Apostol, "Mathematical
-- Analysis", 2nd ed., Thm. 8.27, https://archive.org/details/mathematicalanal0000apos,
-- and https://en.wikipedia.org/wiki/Abel%27s_summation_formula.
module Arithmetic.ProjectionTies where

open import Data.Nat.Base using (ℕ; zero; suc) renaming (_<_ to _<ₙ_)
open import Data.Integer.Base using (ℤ; _+_; _*_; _-_; 0ℤ) renaming (_≤_ to _≤ᶻ_; _<_ to _<ᶻ_)
open import Data.Integer.Properties using (≤∧≢⇒<; *-zeroˡ; _≟_)
open import Data.Integer.Tactic.RingSolver using (solve-∀)
open import Relation.Binary.PropositionalEquality as PE using (_≡_)
open import Relation.Nullary using (yes; no)
open import Finite.SumZ using (sumZ; sumZ-cong)
open import Arithmetic.ProjectionAbel using (projection-abel)

module _ (g E E′ : ℕ → ℤ) (E0 : E 0 ≡ 0ℤ) (E′0 : E′ 0 ≡ 0ℤ)
         (desc : ∀ j → g (suc j) ≤ᶻ g j) where

  -- The Abel-summation correction term, instantiated at an arbitrary prefix
  -- sequence F; matches `Arithmetic.ProjectionAbel.h` up to the choice of F.
  h : (ℕ → ℤ) → ℕ → ℤ
  h F j = (g j - g (suc j)) * F (suc j)

  -- At a tie (g (j+1) ≡ g j) the correction coefficient vanishes, so the
  -- term of h is 0 no matter which prefix sequence is plugged in.
  tie-term : ∀ F j → g (suc j) ≡ g j → h F j ≡ 0ℤ
  tie-term F j eq =
    PE.trans (PE.cong (_* F (suc j)) coeff0) (*-zeroˡ (F (suc j)))
    where
    z : ∀ a → a - a ≡ 0ℤ
    z = solve-∀
    coeff0 : g j - g (suc j) ≡ 0ℤ
    coeff0 = PE.trans (PE.sym (PE.cong (g j -_) (PE.sym eq))) (z (g j))

  -- Term-by-term agreement of the two correction sums, using agreement of
  -- E, E′ at strict drops of g (given) and at ties (vacuous, shown above).
  module _ (n : ℕ) (dropEq : ∀ j → j <ₙ n → g (suc j) <ᶻ g j → E (suc j) ≡ E′ (suc j)) where

    hEq : ∀ j → j <ₙ n → h E j ≡ h E′ j
    hEq j j<n with g (suc j) ≟ g j
    ... | yes eq = PE.trans (tie-term E j eq) (PE.sym (tie-term E′ j eq))
    ... | no neq = PE.cong (λ t → (g j - g (suc j)) * t) (dropEq j j<n (≤∧≢⇒< (desc j) neq))

    -- The weighted increment sum is unchanged: agreement at the final prefix
    -- and at every strict drop below n suffices, by two applications of
    -- `projection-abel` (once for E, once for E′) and the term-by-term
    -- comparison `hEq` of their correction sums.
    projection-ties : E n ≡ E′ n →
      sumZ n (λ j → g j * (E (suc j) - E j)) ≡ sumZ n (λ j → g j * (E′ (suc j) - E′ j))
    projection-ties Enₑ =
      PE.trans (projection-abel g E E0 n)
        (PE.trans (PE.cong₂ _+_ (PE.cong (g n *_) Enₑ) (sumZ-cong n hEq))
          (PE.sym (projection-abel g E′ E′0 n)))
