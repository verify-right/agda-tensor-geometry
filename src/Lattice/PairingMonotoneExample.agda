{-# OPTIONS --safe --without-K #-}
-- Example for `PairingMonotone` (report degen_semicontinu, T4/T5): V = k², F : V ⊃ ⟨e₁⟩ ⊃ 0 fixed, G(t) : V ⊃ ⟨(1,t)⟩ ⊃ 0.
-- The table rᵢⱼ = dim (Fᵢ ∩ Gⱼ) is rK for t ≠ 0 and r0 for t = 0 (the two lines coincide). The entries are computed by
-- hand in the report; here the consequences are checked by evaluation:
--   * r0 ≥ rK entrywise, equal boundary;
--   * the joint grade w(0,0) rises 0 → 1 while w(0,1) falls 1 → 0, with equal row sums (no semicontinuity of grades);
--   * with weights (−1, 1) the pairing rises −2 → 2 (opposition is lost at t = 0).
module Lattice.PairingMonotoneExample where

open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Integer.Base using (ℤ; +_; -[1+_])
open import Data.Product.Base using (_×_; _,_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Lattice.PairingMonotone using (Σ<; w; pair)

rK r0 : ℕ → ℕ → ℤ
rK 0 0 = + 2
rK 0 1 = + 1
rK 1 0 = + 1
rK _ _ = + 0
r0 0 0 = + 2
r0 0 1 = + 1
r0 1 0 = + 1
r0 1 1 = + 1
r0 _ _ = + 0

weights : ℕ → ℤ
weights 0 = -[1+ 0 ]
weights _ = + 1

grade-up : w rK 0 0 ≡ + 0 × w r0 0 0 ≡ + 1
grade-up = refl , refl

grade-down : w rK 0 1 ≡ + 1 × w r0 0 1 ≡ + 0
grade-down = refl , refl

row-sums : Σ< 2 (w rK 0) ≡ Σ< 2 (w r0 0)
row-sums = refl

pairing : pair 2 2 weights weights rK ≡ -[1+ 1 ] × pair 2 2 weights weights r0 ≡ + 2
pairing = refl , refl
