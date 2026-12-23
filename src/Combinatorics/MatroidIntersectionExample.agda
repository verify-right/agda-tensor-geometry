{-# OPTIONS --safe --without-K #-}
-- Two graphic matroids on the edge set {0,1,2}.
--   A: edges 0 = (0,1), 1 = (0,1), 2 = (1,2)     (0 and 1 parallel)
--   B: edges 0 = (0,1), 1 = (1,2), 2 = (1,2)     (1 and 2 parallel)
-- I = {1} is a maximal but not maximum common independent set.  The exchange graph has the
-- shortest source–sink path 2 → 1 → 0, and augmentation yields {0,2}.
module Combinatorics.MatroidIntersectionExample where

open import Data.Nat.Base using (ℕ; _+_)
open import Data.Fin.Base using (Fin) renaming (zero to fz; suc to fs)
open import Data.Product.Base using (_,_; _×_)
open import Data.Bool.Base using (Bool; true; false)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Combinatorics.FinSet using (Mask; cnt)
open import Combinatorics.Matroid
open import Combinatorics.MatroidIntersection
open import Combinatorics.GraphicMatroid using (graphic)

ea eb : Fin 3 → Fin 3 × Fin 3
ea fz = fz , fs fz
ea (fs fz) = fz , fs fz
ea (fs (fs fz)) = fs fz , fs (fs fz)
eb fz = fz , fs fz
eb (fs fz) = fs fz , fs (fs fz)
eb (fs (fs fz)) = fs fz , fs (fs fz)

M₁ M₂ : Matroid 3
M₁ = graphic 3 3 ea
M₂ = graphic 3 3 eb

open import Combinatorics.GraphicRank 3 using (rank≡length⇒forest)
open import Combinatorics.GraphicMatroid 3 3 ea using () renaming (Indep to Ind₁)

-- The optimiser starting from the empty set.
opt : Optimal M₁ M₂
opt = Optimise.maximum M₁ M₂

size : cnt (Optimal.I opt) ≡ 2
size = refl

-- Primal and dual certificates have equal value.
value : Optimal.k₁ opt + Optimal.k₂ opt ≡ 2
value = refl

-- Starting from the maximal set {1}: the augmenting path 2 → 1 → 0 produces {0,2}.
open import Data.Nat.Base using (s≤s; z≤n)

I₁ : Mask 3
I₁ fz = false
I₁ (fs fz) = true
I₁ (fs (fs fz)) = false

ind₁ : Matroid.Ind M₁ I₁
ind₁ = rank≡length⇒forest _ refl

ind₂ : Matroid.Ind M₂ I₁
ind₂ = rank≡length⇒forest _ refl

opt₁ : Optimal M₁ M₂
opt₁ = Optimise.optimise M₁ M₂ 2 I₁ ind₁ ind₂ (s≤s (s≤s (s≤s z≤n)))

result : (Optimal.I opt₁ fz ≡ true) × (Optimal.I opt₁ (fs fz) ≡ false) × (Optimal.I opt₁ (fs (fs fz)) ≡ true)
result = refl , refl , refl
