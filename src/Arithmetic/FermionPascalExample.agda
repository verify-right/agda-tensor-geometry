{-# OPTIONS --safe --without-K #-}
-- Two fermions in three modes: the pairing, its inverse at two energy bounds, and one
-- entry of the left-inverse identity, all by evaluation.
--
-- The states {0,1}, {0,2}, {1,2} have energies 4, 6, 8. Rows and columns in this order:
--   pairing   = [[ 1,  2,  1], [−2, −5, −3], [1, 3, 3]],
--   H = 8:  pairing⁻¹ = [[ 6,  3,  1], [−3, −2, −1], [1, 1, 1]],
--   H = 6:  pairing⁻¹ = [[ 5,  2], [−2, −1]]   (labels {0,1}, {0,2}).
-- The H = 6 inverse is not the restriction of the H = 8 inverse: inverting and restricting
-- to a downset do not commute, so `Arithmetic.FermionPascal.inverse` depends on H.
module Arithmetic.FermionPascalExample where

open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Vec.Base using (Vec; []; _∷_)
open import Data.Integer.Base as ℤ using (+_; -_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Arithmetic.FermionPascal using (pairing; pairing⁻¹; Σ≤)

s01 s02 s12 : Vec (Fin 3) 2
s01 = zero ∷ suc zero ∷ []
s02 = zero ∷ suc (suc zero) ∷ []
s12 = suc zero ∷ suc (suc zero) ∷ []

_ : pairing s02 s01 ≡ - (+ 2)
_ = refl

_ : pairing s12 s12 ≡ + 3
_ = refl

_ : pairing⁻¹ 8 s01 s01 ≡ + 6
_ = refl

_ : pairing⁻¹ 8 s02 s12 ≡ - (+ 1)
_ = refl

_ : pairing⁻¹ 6 s01 s01 ≡ + 5
_ = refl

-- {1,2} has energy 8 > 6, so it is not summed over.
_ : Σ≤ 6 (λ M → pairing⁻¹ 6 s02 M ℤ.* pairing M s02) ≡ + 1
_ = refl

_ : Σ≤ 8 (λ M → pairing⁻¹ 8 s12 M ℤ.* pairing M s01) ≡ + 0
_ = refl
