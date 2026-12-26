{-# OPTIONS --safe --without-K #-}
-- `Nullity-2-2-2`: the nullity correction of `Arithmetic.NullityDefect` for every composite 𝔽₂² → 𝔽₂² → 𝔽₂².
--
-- The queue item has no written definition; it is read here as: evaluate δ and corr on all 16 × 16 pairs (g, f) of
-- 2 × 2 matrices over 𝔽₂. The exact law δ(g∘f) + corr g f = δ g + δ f holds for every pair by `NullityDefect.exact`;
-- this module tabulates the corrections by computation. Result: corr = 0 for 183 pairs, 1 for 72 pairs and 2 for
-- the single pair g = f = 0. The table is reproduced by examples/python/nullity_222_f2.py.
module Arithmetic.Nullity222Example where

open import Data.Bool.Base using (Bool; true; false; if_then_else_)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.List.Base using (List; []; _∷_; concatMap; map; length)
open import Data.Nat.Base using (ℕ; _≡ᵇ_; _+_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Freyd.F2 using (i; o; isField; inverse; nontrivial)
open import Arithmetic.NullityDefect isField inverse nontrivial using (Map; δ; corr; compose)

entry : Bool → Fin 2
entry true = suc zero
entry false = zero

-- The matrix with the four given entries, in row-major order.
mat : Bool → Bool → Bool → Bool → Map 2 2
mat a b c d zero zero = entry a
mat a b c d zero (suc _) = entry b
mat a b c d (suc _) zero = entry c
mat a b c d (suc _) (suc _) = entry d

bools : List Bool
bools = false ∷ true ∷ []

matrices : List (Map 2 2)
matrices = concatMap (λ a → concatMap (λ b → concatMap (λ c → map (mat a b c) bools) bools) bools) bools

pairs : List ℕ
pairs = concatMap (λ g → map (λ f → corr g f) matrices) matrices

count : ℕ → List ℕ → ℕ
count k [] = 0
count k (x ∷ xs) = (if x ≡ᵇ k then 1 else 0) + count k xs

total : length pairs ≡ 256
total = refl

corr-0 : count 0 pairs ≡ 183
corr-0 = refl

corr-1 : count 1 pairs ≡ 72
corr-1 = refl

corr-2 : count 2 pairs ≡ 1
corr-2 = refl
