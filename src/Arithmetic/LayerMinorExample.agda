{-# OPTIONS --safe --without-K #-}
module Arithmetic.LayerMinorExample where

open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Vec.Base using (_∷_; [])
open import Data.Bool.Base using (Bool; true; false; not; _∨_)
open import Relation.Nullary.Decidable using (⌊_⌋)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Arithmetic.LayerSystem using (Seq; convex?)
open import Arithmetic.LayerMinor

-- A decreasing chain K₀ ⊇ K₁ ⊇ K₂ of complexes on {0,1,2} is convex.
K : Seq 3
K zero          (a ∷ b ∷ c ∷ [])  = not c
K (suc zero)    (a ∷ b ∷ c ∷ [])  = not (a ∨ c)
K (suc (suc _)) (a ∷ b ∷ c ∷ [])  = not (a ∨ b ∨ c)

_ : ⌊ convex? 3 K ⌋ ≡ true
_ = refl

-- Windows and links of a convex sequence are convex.
_ : ⌊ convex? 2 (win 1 K) ⌋ ≡ true
_ = refl

_ : ⌊ convex? 3 (lkS (false ∷ true ∷ false ∷ []) K) ⌋ ≡ true
_ = refl
