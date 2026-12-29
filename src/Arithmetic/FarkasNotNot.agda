{-# OPTIONS --safe --without-K #-}
-- Farkas gap under double negation.
--
-- If for every ε > 0 it is not refutable that the ε-relaxation of a finite rational system S
-- has a solution, then S has an exact solution.  This is the last step of the finite
-- pin-extension (R12-GLN-CAMPAIGN §3, "Finally enumerate ..."): the bracket choices are only
-- ¬¬-valid, so the approximate tables are ¬¬-witnessed.
--
-- Proof.  `Arithmetic.FarkasRobust.farkas-robust` is a decidable dichotomy: a solution, or an
-- ε > 0 with no ε-relaxed solution.  The second case contradicts the hypothesis at ε.
-- The dichotomy is passed to `decide`, a helper, rather than matched on a computed term.
-- Only negation introduction is used; no excluded middle.
module Arithmetic.FarkasNotNot where

open import Data.List.Base using (List)
open import Data.List.Relation.Unary.All using (All)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.Product.Base using (∃; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Empty using (⊥-elim)
open import Data.Rational.Base using (0ℚ; _<_)
open import Relation.Nullary.Negation using (¬_)

open import Arithmetic.FarkasComplete
open import Arithmetic.FarkasRobust

-- ε-relaxed solvability of S.
Approx : ∀ {n} → List (Row n) → Set
Approx {n} S = ∀ ε → 0ℚ < ε → ¬ ¬ (∃ λ x → ∀ {r} → r ∈ S → SatRelax ε x r)

private
  decide : ∀ {n} {S : List (Row n)} → Approx S → Robust S → ∃ λ x → All (Sat x) S
  decide ap (inj₁ sol) = sol
  decide ap (inj₂ (ε , ε>0 , no)) = ⊥-elim (ap ε ε>0 (λ { (x , sat) → no x sat }))

exact-of-¬¬approx : ∀ n (S : List (Row n)) → Approx S → ∃ λ x → All (Sat x) S
exact-of-¬¬approx n S ap = decide ap (farkas-robust n S)
