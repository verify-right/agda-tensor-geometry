{-# OPTIONS --safe --without-K #-}
module Arithmetic.DiscreteIVTExample where

open import Data.Fin.Base using (zero; suc)
open import Data.Integer.Base using (ℤ; +_; _≤_; +≤+)
open import Data.Nat.Base using (s≤s; z≤n)
open import Data.Vec.Base using (Vec; _∷_; []; lookup)
open import Data.Product.Base using (_,_)
open import Data.Sum.Base using (inj₁; inj₂)
open import Data.Unit.Base using (tt)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Arithmetic.DiscreteIVT

-- 0, 1, 1, 2, 3 reaches 2 at index 3.
a : Vec ℤ 5
a = + 0 ∷ + 1 ∷ + 1 ∷ + 2 ∷ + 3 ∷ []

steps : Steps a
steps = inj₂ (inj₁ refl) , inj₁ refl , inj₂ (inj₁ refl) , inj₂ (inj₁ refl) , tt

two≤two : + 2 ≤ + 2
two≤two = +≤+ (s≤s (s≤s z≤n))

two≤three : + 2 ≤ + 3
two≤three = +≤+ (s≤s (s≤s z≤n))

zero≤two : + 0 ≤ + 2
zero≤two = +≤+ z≤n

_ : discrete-ivt a steps (+ 2) (inj₁ (zero≤two , two≤three))
      ≡ (suc (suc (suc zero)) , refl)
_ = refl
