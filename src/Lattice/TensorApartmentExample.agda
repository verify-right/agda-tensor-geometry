{-# OPTIONS --safe --without-K #-}
-- A common apartment with three atoms, tensored with one with two atoms (by evaluation).
--
-- First pair of filtrations: atoms 0, 1, 2 at positions (ι, κ) = (0,0), (0,1), (1,1), so the joint-grade table is
-- m = [[1,1],[0,1]]. Second pair: atoms 0, 1 at (0,1), (1,1), so n = [[0,1],[0,1]]. The six tensor atoms give the
-- tensor table, and both sides of Cornut’s identity equal 16.
module Lattice.TensorApartmentExample where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc; s≤s; z≤n)
open import Data.Integer.Base using (ℤ; +_; _*_; _+_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Finite.SumZ using (sumZ)
open import Lattice.TensorPairing using (total; deg; degᶜ; pair)
open import Lattice.TensorApartment
open import HN.Apartment using (δ₀)

ι κ ι′ κ′ : ℕ → ℕ
ι 0 = 0
ι 1 = 0
ι _ = 1
κ 0 = 0
κ _ = 1
ι′ 0 = 0
ι′ _ = 1
κ′ _ = 1

m n : ℕ → ℕ → ℕ
m 0 0 = 1
m 0 1 = 1
m 1 1 = 1
m _ _ = 0
n 0 1 = 1
n 1 1 = 1
n _ _ = 0

h h′ g g′ : ℕ → ℤ
h 0 = + 2
h _ = + 0
g 0 = + 1
g _ = + 0
h′ 0 = + 1
h′ _ = + 0
g′ 1 = + 1
g′ _ = + 0

-- The tables count the atoms of the apartments, cell by cell.
count : ∀ i j → i ℕ.< 2 → j ℕ.< 2 → + m i j ≡ sumZ 3 (λ a → δ₀ (ι a) i * δ₀ (κ a) j)
count 0 0 _ _ = refl
count 0 1 _ _ = refl
count 1 0 _ _ = refl
count 1 1 _ _ = refl
count (suc (suc i)) j (s≤s (s≤s ())) _
count i (suc (suc j)) _ (s≤s (s≤s ()))

count′ : ∀ k l → k ℕ.< 2 → l ℕ.< 2 → + n k l ≡ sumZ 2 (λ b → δ₀ (ι′ b) k * δ₀ (κ′ b) l)
count′ 0 0 _ _ = refl
count′ 0 1 _ _ = refl
count′ 1 0 _ _ = refl
count′ 1 1 _ _ = refl
count′ (suc (suc k)) l (s≤s (s≤s ())) _
count′ k (suc (suc l)) _ (s≤s (s≤s ()))

atoms : sumZ 3 (λ a → sumZ 2 (λ b → (h (ι a) + h′ (ι′ b)) * (g (κ a) + g′ (κ′ b)))) ≡ + 16
atoms = refl

formula : total 2 2 n * pair 2 2 m h g + total 2 2 m * pair 2 2 n h′ g′
        + deg 2 2 m h * degᶜ 2 2 n g′ + degᶜ 2 2 m g * deg 2 2 n h′ ≡ + 16
formula = refl
