{-# OPTIONS --safe --without-K #-}
module Arithmetic.CubeInfluenceExample where

open import Data.Fin.Base using (zero)
open import Data.Nat.Base using (s≤s)
open import Data.Vec.Base using (Vec; _∷_; [])
open import Data.Bool.Base using (Bool; true; false; if_then_else_)
open import Data.Rational.Base using (ℚ; 1ℚ; _+_; _*_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Arithmetic.CubeSums using (sumV)
open import Arithmetic.CubeInfluence

f : Vec Bool 1 → ℚ
f (b ∷ []) = if b then 1ℚ + 1ℚ + 1ℚ else 1ℚ

-- f = (1, 3): Σₓ (Δf)² = 4 + 4 = 8.
_ : sumV (λ x → Δ zero f x * Δ zero f x) ≡ (1ℚ + 1ℚ) * (1ℚ + 1ℚ) + (1ℚ + 1ℚ) * (1ℚ + 1ℚ)
_ = refl

_ = influence-identity zero f
_ = total-influence-bound 1 f (λ { (false ∷ []) () ; (true ∷ []) (s≤s ()) })
