{-# OPTIONS --safe --without-K #-}
module Arithmetic.FermionPrescribedExample where

open import Arithmetic.FermionPrescribed using (occupying; vacating; toBasis)
open import Data.Bool.Base using (true; false)
open import Data.Fin.Base using (zero; suc)
open import Data.Nat.Base using (z≤n; s≤s)
open import Data.Product.Base using (proj₁)
open import Data.Vec.Base using ([]; _∷_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

-- Four modes, degree 2. The degree-2 basis of `Arithmetic.FermionBasis`
-- lists 1100, 1010, 1001, 0110, 0101, 0011 as labels 0, ..., 5.

-- Mode 2 occupied: front 1 of 3 modes is 100; inserting true at 2 gives 1010.
_ : proj₁ (occupying {Q = 4} {ℓ = 2} (suc (suc zero)) (s≤s z≤n) (s≤s (s≤s z≤n)))
    ≡ true ∷ false ∷ true ∷ false ∷ []
_ = refl

_ : proj₁ (toBasis (occupying {Q = 4} {ℓ = 2} (suc (suc zero)) (s≤s z≤n) (s≤s (s≤s z≤n))))
    ≡ suc zero
_ = refl

-- Mode 0 vacant: front 2 of 3 modes is 110; inserting false at 0 gives 0110.
_ : proj₁ (vacating {Q = 4} {ℓ = 2} zero (s≤s (s≤s (s≤s z≤n))))
    ≡ false ∷ true ∷ true ∷ false ∷ []
_ = refl

_ : proj₁ (toBasis (vacating {Q = 4} {ℓ = 2} zero (s≤s (s≤s (s≤s z≤n)))))
    ≡ suc (suc (suc zero))
_ = refl
