{-# OPTIONS --safe --without-K #-}
module Arithmetic.FiniteAverageExample where

open import Data.Fin.Base using (zero; suc)
open import Data.Vec.Base using (Vec; _∷_; [])
open import Relation.Nullary.Decidable using (toWitness)
open import Data.Unit.Base using (tt)
open import Data.Vec.Relation.Unary.All using (_∷_; [])
open import Data.Product.Base using (_,_)
open import Data.Rational.Base using (0ℚ; 1ℚ; ½; ℚ)
import Data.Rational.Properties as R
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Arithmetic.FiniteAverage

w : Vec ℚ 2
w = ½ ∷ ½ ∷ []

nn : Nonneg w
nn = toWitness {a? = 0ℚ R.≤? ½} tt ∷ toWitness {a? = 0ℚ R.≤? ½} tt ∷ []

-- Values 1ℚ and 0ℚ with equal weights: the average ½ is at least 0ℚ.
_ = avg-witness w (1ℚ ∷ 0ℚ ∷ []) (nn) refl
