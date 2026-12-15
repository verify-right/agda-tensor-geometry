{-# OPTIONS --safe --without-K #-}
-- The coordinate flags of F₂² in M₃ (`Lattice.M3Example`): A, B the coordinate lines, C the diagonal.
-- C does not split across A and B: C ∧ A = C ∧ B = 0, so δ(C) = ρ C + ρ 0 − 0 − 0 = 1.
-- A splits (A = A ∧ A ∨ A ∧ B), so δ(A) = 0. The equation of `Lattice.Splitting` is checked by computation.
module Lattice.SplittingExample where

open import Data.Nat.Base using (ℕ; _+_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Lattice.M3Example
open import Lattice.Splitting L using (defect; defect-equation; split⇔defect-zero)
open import Lattice.Valued L using (Valuation)

bottom : ∀ x → O ≡ O ∧ x
bottom O = refl
bottom A = refl
bottom B = refl
bottom C = refl
bottom T = refl

disjoint : A ∧ B ≡ (A ∧ B) ∧ O
disjoint = refl

defect-C : defect dimension O bottom A B disjoint C ≡ 1
defect-C = refl

defect-A : defect dimension O bottom A B disjoint A ≡ 0
defect-A = refl

equation-C : dim C + dim O ≡ dim (C ∧ A) + dim (C ∧ B) + defect dimension O bottom A B disjoint C
equation-C = refl
