{-# OPTIONS --safe --without-K #-}
-- The nested defect is not supermodular in general: the lattice M₃.
--
-- In M₃, the subspaces of F₂² with val = dimension (`Lattice.M3Example`), take the nested pair A ≤ T
-- (a line inside the plane) and the other two lines B, C. The nested defect Δ(S) = val(T∧S) − val(A∧S) of
-- `HN.NestedLength` gives Δ B = Δ C = 1, Δ(B∧C) = 0 and Δ(B∨C) = 1, so
--     Δ B + Δ C = 2 > 1 = Δ(B∧C) + Δ(B∨C):
-- Δ is not supermodular (`not-supermodular`), and D + w·Δ with D = 0 and w = 1 is not either
-- (`not-supermodular-D′`). This is why `HN.NestedPerturbation` takes supermodularity of the perturbed degree
-- as a hypothesis; `HN.NestedSupermodular` shows it holds when L and L′ meet-distribute over joins, which M₃
-- violates (`A ∧ (B ∨ C) = A` but `(A∧B) ∨ (A∧C) = O`). Subgroups of (ℤ/p)² form such a lattice.
module Presentation.NestedSupermodularFailure where

open import Data.Nat.Base using (ℕ)
open import Data.Integer.Base using (ℤ; +_; _+_; _-_; _*_; 0ℤ) renaming (_≤_ to _≤ᶻ_)
open import Data.Product.Base using (_×_; _,_)
open import Relation.Nullary using (¬_)
open import Relation.Binary.PropositionalEquality as PE using (_≡_)
open import Lattice.M3Example
import HN.NestedLength L as NL

-- A ≤ T in the order of `L` is A ≡ A ∧ T.
A≤T : A ≡ A ∧ T
A≤T = PE.refl

open NL.Nested dimension A T A≤T using (Δ)

Δ-B : Δ B ≡ + 1
Δ-B = PE.refl

Δ-C : Δ C ≡ + 1
Δ-C = PE.refl

Δ-meet : Δ (B ∧ C) ≡ 0ℤ
Δ-meet = PE.refl

Δ-join : Δ (B ∨ C) ≡ + 1
Δ-join = PE.refl

not-supermodular : ¬ (Δ B + Δ C ≤ᶻ Δ (B ∧ C) + Δ (B ∨ C))
not-supermodular (Data.Integer.Base.+≤+ (Data.Nat.Base.s≤s ()))
  where import Data.Nat.Base

-- D = 0 and w = 1: the perturbed degree D′ x = 0 + 1 · Δ x fails the same inequality.
not-supermodular-D′ : ¬ ((0ℤ + + 1 * Δ B) + (0ℤ + + 1 * Δ C) ≤ᶻ (0ℤ + + 1 * Δ (B ∧ C)) + (0ℤ + + 1 * Δ (B ∨ C)))
not-supermodular-D′ (Data.Integer.Base.+≤+ (Data.Nat.Base.s≤s ()))
  where import Data.Nat.Base

-- M₃ is not meet-distributive at (B, C) for the line A: A ∧ (B ∨ C) = A but (A∧B) ∨ (A∧C) = O.
not-distributive : A ∧ (B ∨ C) ≡ A × ¬ ((A ∧ B) ∨ (A ∧ C) ≡ A)
not-distributive = PE.refl , λ ()
