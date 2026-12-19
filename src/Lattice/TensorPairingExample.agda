{-# OPTIONS --safe --without-K #-}
-- Numerical check of `Lattice.TensorPairing.tensor-pair` on two small tables (by evaluation).
--   m = [[1,1],[0,2]] with h = (2,0), g = (1,0);   n = [[2,0],[1,1]] with h′ = (1,0), g′ = (0,1).
module Lattice.TensorPairingExample where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc)
open import Data.Integer.Base using (ℤ; +_; _*_; _+_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Lattice.TensorPairing

m n : ℕ → ℕ → ℕ
m 0 0 = 1
m 0 1 = 1
m 1 1 = 2
m _ _ = 0
n 0 0 = 2
n 1 0 = 1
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

-- Left side: the 16-term tensor sum. Right side: total n · pair m + total m · pair n + deg_m h · deg_n g′ + deg_m g · deg_n h′.
left≡right : tpair 2 2 2 2 m n h h′ g g′ ≡ + 14
left≡right = refl

formula : total 2 2 n * pair 2 2 m h g + total 2 2 m * pair 2 2 n h′ g′ + deg 2 2 m h * degᶜ 2 2 n g′ + degᶜ 2 2 m g * deg 2 2 n h′ ≡ + 14
formula = refl
