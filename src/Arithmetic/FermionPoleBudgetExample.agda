{-# OPTIONS --safe --without-K #-}
-- Clearing exponent L = 2: two words of doubled energy 3 each, so
-- w = u + v = 6 = 2(L + 1). Take each word to be three fields of mode 0.
-- Matching all three pairs gives (p, r) = (3, 0); matching two pairs gives
-- (p, r) = (2, 2).
module Arithmetic.FermionPoleBudgetExample where

open import Data.Nat.Base using (_≤_; z<s)
open import Data.Nat.GeneralisedArithmetic using (iterate)
open import Data.Integer.Base using (ℤ; +_; -[1+_]; _-_; 0ℤ; 1ℤ)
open import Data.List.Base using (List; []; _∷_; map)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Arithmetic.FermionKernel using (F; R; Δ)
open import Arithmetic.FermionPoleBudget

-- The pole orders.
complete-order : 3 ≡ 3
complete-order = full-order {w = 6} {r = 0} refl refl refl

incomplete-order : 2 ≤ 2
incomplete-order = partial-order {w = 6} {r = 2} refl refl z<s

-- The cleared coefficients at every integer degree.
complete : ∀ s → iterate Δ (F 3) 2 s - iterate Δ (R 3) 2 s ≡ 1ℤ
complete = cleared-coefficient {w = 6} {p = 3} {r = 0} {L = 2} refl refl

incomplete : ∀ s → iterate Δ (F 2) 2 s - iterate Δ (R 2) 2 s ≡ 0ℤ
incomplete = cleared-coefficient {w = 6} {p = 2} {r = 2} {L = 2} refl refl

-- The same coefficients computed on degrees -2, …, 3.
window : List ℤ
window = -[1+ 1 ] ∷ -[1+ 0 ] ∷ + 0 ∷ + 1 ∷ + 2 ∷ + 3 ∷ []

complete-window : map (λ s → iterate Δ (F 3) 2 s - iterate Δ (R 3) 2 s) window
                ≡ 1ℤ ∷ 1ℤ ∷ 1ℤ ∷ 1ℤ ∷ 1ℤ ∷ 1ℤ ∷ []
complete-window = refl

incomplete-window : map (λ s → iterate Δ (F 2) 2 s - iterate Δ (R 2) 2 s) window
                  ≡ 0ℤ ∷ 0ℤ ∷ 0ℤ ∷ 0ℤ ∷ 0ℤ ∷ 0ℤ ∷ []
incomplete-window = refl
