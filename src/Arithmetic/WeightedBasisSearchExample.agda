{-# OPTIONS --safe --without-K #-}
-- p = 2, pool of three rows in ℤ²: (1,1) weight 2, (1,3) weight 1, (1,0) weight 0.
-- Selections of two rows: {r₀,r₁} det −2 (v = 1), {r₀,r₂} det −1 (v = 0), {r₁,r₂} det −3 (v = 0); repeated rows are singular.
-- Scores Σ H − v: 2 for {r₀,r₁}, 2 for {r₀,r₂}, 1 for {r₁,r₂}. The search returns the selection (r₂, r₀), score 2: ties keep the selection found later in the enumeration.
module Arithmetic.WeightedBasisSearchExample where

open import Data.Nat.Base using (ℕ)
open import Data.Nat.Primality using (prime[2])
open import Data.Fin.Base using (Fin) renaming (zero to fz; suc to fs)
open import Data.Vec.Base using (Vec; _∷_; [])
open import Data.Integer.Base using (ℤ; +_)
open import Data.Bool.Base using (Bool; true; false)
open import Data.Sum.Base using (inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

pool : Fin 3 → Fin 2 → ℤ
pool fz fz = + 1
pool fz (fs fz) = + 1
pool (fs fz) fz = + 1
pool (fs fz) (fs fz) = + 3
pool (fs (fs fz)) fz = + 1
pool (fs (fs fz)) (fs fz) = + 0

weight : Fin 3 → ℕ
weight fz = 2
weight (fs fz) = 1
weight (fs (fs fz)) = 0

open import Arithmetic.WeightedBasisSearch 0 prime[2] pool weight

-- The search finds an admissible best selection.
found : Search (allSel 2) → Bool
found (inj₁ _) = false
found (inj₂ _) = true

found-best : found optimum ≡ true
found-best = refl

-- Its selection and the exponent of 2 in its determinant.
chosen : Search (allSel 2) → Vec (Fin 3) 2 → Vec (Fin 3) 2
chosen (inj₁ _) d = d
chosen (inj₂ B) _ = Best.sel B

open import Data.Fin.Base using (toℕ)
open import Data.Vec.Base using (map)
selection : map toℕ (chosen optimum (fz ∷ fz ∷ [])) ≡ (2 ∷ 0 ∷ [])
selection = refl
