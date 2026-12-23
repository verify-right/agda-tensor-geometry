{-# OPTIONS --safe --without-K #-}
module Arithmetic.CubePartitionExample where

open import Data.Vec.Base using (Vec; _∷_; [])
open import Data.Bool.Base using (true; false)
open import Data.Unit.Base using (tt)
open import Data.Product.Base using (_,_)
open import Data.Rational.Base using (ℚ; 1ℚ; _+_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Arithmetic.CubeWeighted using (Pred; ⊤ᵖ; DownClosed; NN; 0≤1)
open import Arithmetic.CubeCorrelation using (Z; NNσ)
open import Arithmetic.CubePartition

-- The full complex on one vertex: Z(σ) = 1 + σ.
σ : Vec ℚ 1
σ = 1ℚ ∷ []

_ : Z ⊤ᵖ σ ≡ 1ℚ + 1ℚ
_ = refl

nσ : NNσ σ
nσ = 0≤1 , tt

full : DownClosed {1} ⊤ᵖ
full _ _ _ _ = refl

-- Z(σ+σ) = 3 ≤ Z(σ)² = 4.
_ = Z-submultiplicative σ σ nσ nσ ⊤ᵖ full
_ = Z-lower σ nσ ⊤ᵖ refl
_ = lk-expansion σ σ ⊤ᵖ full
