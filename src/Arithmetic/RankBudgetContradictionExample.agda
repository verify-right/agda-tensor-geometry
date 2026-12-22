{-# OPTIONS --safe --without-K #-}
-- One concrete instance of
-- Arithmetic.RankBudgetContradiction.witnessed-failure-excludes-approximants:
-- a one-element prime list and a supplied failure of the approximant at its
-- only prime. The matrix certificate s is left as a hypothesis, as in
-- Arithmetic.RankThresholdFamilyExample: nothing in the library already
-- constructs a concrete Smith certificate, and building one is not part of
-- this task.
module Arithmetic.RankBudgetContradictionExample where

open import Data.Nat.Base using (ℕ; zero)
open import Data.List.Base using (List; _∷_; [])
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.Any using (here)
open import Data.List.Relation.Unary.All using (All) renaming ([] to []ᴬ; _∷_ to _∷ᴬ_)
import Data.List.Relation.Unary.All as All
open import Relation.Nullary using (¬_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Algebra.Bundles using (CommutativeRing)
import Data.Integer.Properties as ℤP
private
  Zring = ℤP.+-*-commutativeRing
open import Matrix.Base (CommutativeRing.semiring Zring) using (Matrix)
open import Integer.Smith using (Result)
open import Arithmetic.MinorPrimePower using (Approximant)
open import Arithmetic.RankBudgetContradiction using (witnessed-failure-excludes-approximants)

module _ {m n} {X : Matrix m n} (s : Result X) (e ρ : ℕ → ℕ)
  (¬apx : ¬ Approximant s zero (e zero) (ρ zero)) where

  qs : List ℕ
  qs = zero ∷ []

  0∈qs : zero ∈ qs
  0∈qs = here refl

  -- The All hypothesis over the singleton list [ zero ] is excluded by the
  -- supplied failure at its only prime.
  ¬All : ¬ All (λ q → Approximant s q (e q) (ρ q)) qs
  ¬All = witnessed-failure-excludes-approximants s e ρ 0∈qs ¬apx

  -- On a singleton list, All.lookup at the (unique) membership proof returns
  -- the head of the All proof definitionally: the contradiction's
  -- computational content is checked by refl, with no decision or search.
  lookup-is-head : (apx : Approximant s zero (e zero) (ρ zero)) →
    All.lookup {P = λ q → Approximant s q (e q) (ρ q)} (apx ∷ᴬ []ᴬ) 0∈qs ≡ apx
  lookup-is-head apx = refl
