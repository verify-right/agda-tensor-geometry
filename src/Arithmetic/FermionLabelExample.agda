{-# OPTIONS --safe --without-K #-}
-- Occupation-number states and increasing words on four modes, by evaluation.
--
-- The state x occupies modes 0, 2, 3 (mode 0 is the head). Its word is 0 < 2 < 3 and
-- both energies are 1 + 5 + 7 = 13. `basis↔increasing` lists the C(4,2) = 6 two-fermion
-- words in the order of `Arithmetic.FermionBasis.decode`: words containing mode 0 first.
module Arithmetic.FermionLabelExample where

open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Vec.Base using (Vec; []; _∷_)
open import Data.Bool.Base using (true; false)
open import Data.Product.Base using (proj₁)
open import Function.Bundles using (Inverse)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

open import Arithmetic.FermionBasis using (State)
open import Arithmetic.FermionEnergy using (energy)
import Arithmetic.FermionPascal as Pascal
open import Arithmetic.FermionLabel using (occupied; occupation; basis↔increasing)

x : State 4
x = true ∷ false ∷ true ∷ true ∷ []

_ : occupied x refl ≡ zero ∷ suc (suc zero) ∷ suc (suc (suc zero)) ∷ []
_ = refl

_ : occupation (zero ∷ suc (suc zero) ∷ suc (suc (suc zero)) ∷ []) ≡ x
_ = refl

_ : energy x ≡ 13
_ = refl

_ : Pascal.energy (occupied x refl) ≡ 13
_ = refl

word : Fin 6 → Vec (Fin 4) 2
word i = proj₁ (Inverse.to (basis↔increasing {4} {2}) i)

_ : word zero ≡ zero ∷ suc zero ∷ []
_ = refl

_ : word (suc (suc zero)) ≡ zero ∷ suc (suc (suc zero)) ∷ []
_ = refl

_ : word (suc (suc (suc (suc (suc zero))))) ≡ suc (suc zero) ∷ suc (suc (suc zero)) ∷ []
_ = refl
