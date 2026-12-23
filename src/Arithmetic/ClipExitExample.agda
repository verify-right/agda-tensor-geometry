{-# OPTIONS --safe --without-K #-}
-- The walk from (2,0) along (−2,0), (0,1) and the half-plane x ≥ 1: the
-- first edge leaves it, crossing x = 1 at t = 1/2.
module Arithmetic.ClipExitExample where

open import Arithmetic.ClipExit
open import Data.Bool.Base using (Bool; true; false)
open import Data.Integer.Base using (+_; -[1+_])
open import Data.List.Base using ([]; _∷_)
open import Data.Product.Base using (_,_)
open import Data.Rational.Base using (ℚ; _/_; 0ℚ; _≤_)
import Data.Rational.Properties as Q
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Relation.Nullary.Decidable using (toWitness)
open import Data.Unit.Base using (tt)

private
  1ℚ′ 2ℚ : ℚ
  1ℚ′ = (+ 1) / 1
  2ℚ = (+ 2) / 1
  -2ℚ = (-[1+ 1 ]) / 1

exits? : ∀ {u c p E} → Exit u c p E → Bool
exits? (stays _) = false
exits? (exits _) = true

crossing-t : ∀ {u c p E} → Exit u c p E → ℚ
crossing-t (stays _) = 0ℚ
crossing-t (exits X) = Crossing.t X

walk = first-exit (1ℚ′ , 0ℚ) 1ℚ′ (2ℚ , 0ℚ) ((-2ℚ , 0ℚ) ∷ (0ℚ , 1ℚ′) ∷ [])
        (toWitness {a? = 1ℚ′ Q.≤? 1ℚ′ * 2ℚ + 0ℚ * 0ℚ} tt)
  where open import Data.Rational.Base using (_+_; _*_)

leaves : exits? walk ≡ true
leaves = refl

half : crossing-t walk ≡ (+ 1) / 2
half = refl
