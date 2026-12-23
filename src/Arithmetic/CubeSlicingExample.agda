{-# OPTIONS --safe --without-K #-}
module Arithmetic.CubeSlicingExample where

open import Data.Fin.Base using (zero; suc)
open import Data.Bool.Base using (true; false)
open import Data.Vec.Base using (_∷_; [])
open import Data.Sum.Base using (inj₁; inj₂)
open import Data.Product.Base using (_,_)
open import Data.Rational.Base using (ℚ; 0ℚ; 1ℚ; ½)
import Data.Rational.Properties as R
open import Relation.Nullary.Decidable using (toWitness)
open import Data.Unit.Base using (tt)
open import Arithmetic.CubeSlicing using ()
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Arithmetic.CubeBasics
open import Arithmetic.CubeSlicing
open import Arithmetic.CutMasks using (⊕; ⊖; 0s)

-- ℓ = x₁ − ½ on the square.
w : _
w = 1ℚ ∷ 0ℚ ∷ []

_ : ℓ w ½ (false ∷ false ∷ []) ≡ ℓ w ½ (false ∷ false ∷ [])
_ = refl

_ : Sliced w ½ (false ∷ true ∷ []) zero
_ = toWitness {a? = sliced? w ½ (false ∷ true ∷ []) zero} tt

-- Direction 2 has weight 0 and is never sliced.
_ = not-sliced-zero w ½ (false ∷ true ∷ []) (suc zero) refl

_ : sgn (ℓ w ½ (false ∷ true ∷ [])) ≡ ⊖
_ = refl
