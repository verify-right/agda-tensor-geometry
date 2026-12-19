{-# OPTIONS --safe --without-K #-}
-- Joint-grade table w = [[1,1],[0,2]] with weights γ = δ = (0,1): the antitone, actual and comonotone pairings are 1, 2, 2.
module Lattice.RearrangementExample where

open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Integer.Base using (ℤ; +_; _≤_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Lattice.PairingMonotone using (pair)
open import Lattice.Rearrangement using (lower; upper)

-- cumulative table r i j = Σ_{i′≥i, j′≥j} w i′ j′
r : ℕ → ℕ → ℤ
r 0 0 = + 4
r 0 1 = + 3
r 1 0 = + 2
r 1 1 = + 2
r _ _ = + 0

γ : ℕ → ℤ
γ i = + i

antitone : pair 2 2 γ γ (lower r) ≡ + 1
antitone = refl

actual : pair 2 2 γ γ r ≡ + 2
actual = refl

comonotone : pair 2 2 γ γ (upper r) ≡ + 2
comonotone = refl
