{-# OPTIONS --safe --without-K #-}
-- Two singleton matrices with entries 2 and 3. In the first power
-- the two degree groups occupy opposite diagonal positions.
module Arithmetic.DegreeScatterExample where

open import Data.Nat.Properties using (+-*-commutativeSemiring)
open import Data.List.Base using ([]; _∷_)
open import Data.Fin.Base using (zero; suc)
open import Data.Product.Base using (_,_)
open import Data.Unit.Base using (tt)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Tensor.Finite +-*-commutativeSemiring using (Tensor)
open import Tensor.Legwise using (leg; end)
open import Arithmetic.DegreeScatter +-*-commutativeSemiring using (module Groups)

private
  S T : Tensor (1 ∷ 1 ∷ [])
  S _ = 2
  T _ = 3
  module G = Groups (leg end) S T

left : G.padded 1 (suc zero) (zero , zero , tt) ≡ 2
left = refl

right : G.padded 1 zero (suc zero , suc zero , tt) ≡ 3
right = refl

mixed : G.padded 1 (suc zero) (zero , suc zero , tt) ≡ 0
mixed = refl

empty-word : G.padded 0 zero (zero , zero , tt) ≡ 1
empty-word = refl

-- Both words of weight one share a degree group. Their copy labels
-- agree on the diagonal and disagree between the two middle entries.
two-copies : G.padded 2 (suc zero) (suc zero , suc zero , tt) ≡ 6
two-copies = refl

cross-copy : G.padded 2 (suc zero) (suc zero , suc (suc zero) , tt) ≡ 0
cross-copy = refl
