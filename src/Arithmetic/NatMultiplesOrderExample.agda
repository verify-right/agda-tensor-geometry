{-# OPTIONS --safe --without-K #-}
-- ℕ with its usual order satisfies the axioms; hence reflection and injectivity
-- of n ↦ n × 1.
module Arithmetic.NatMultiplesOrderExample where

open import Data.Nat.Base using (ℕ; _≤_; z≤n; _+_)
import Data.Nat.Properties as NP
open import Data.Empty using (⊥)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong)
open import Algebra.Properties.Semiring.Mult NP.+-*-semiring using (_×_)
open import Arithmetic.NatMultiplesOrder

ax : OrderAxioms NP.+-*-semiring _≤_
ax = record
  { reflexive = λ { refl → NP.≤-refl }
  ; ≤-trans = NP.≤-trans
  ; +-monoʳ = NP.+-monoʳ-≤ _
  ; +-cancelʳ = NP.+-cancelˡ-≤ _ _ _
  ; 0≤1 = z≤n
  ; ¬1≤0 = λ ()
  }

reflect : Reflect NP.+-*-semiring _≤_
reflect = reflect-from-axioms NP.+-*-semiring _≤_ ax

inj : ∀ {a b} → (a × 1) ≡ (b × 1) → a ≡ b
inj = inj-from-reflect NP.+-*-semiring _≤_ (λ { refl → NP.≤-refl }) reflect

check : (3 × 1) ≡ 3
check = refl

-- 3 × 1 ≤ 5 × 1 reflects to 3 ≤ 5.
check₂ : 3 ≤ 5
check₂ = reflect {3} {5} (NP.+-monoʳ-≤ 1 (NP.+-monoʳ-≤ 1 (NP.+-monoʳ-≤ 1 z≤n)))
