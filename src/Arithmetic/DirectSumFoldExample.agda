{-# OPTIONS --safe --without-K #-}
module Arithmetic.DirectSumFoldExample where

open import Data.List.Base using ([] ; _∷_)
open import Data.Nat.Base using (ℕ; zero; suc; _+_)
open import Data.Nat.Properties using (+-*-commutativeSemiring)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Product.Base using (_,_)
open import Data.Unit.Base using (tt)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Tensor.Finite +-*-commutativeSemiring using (Tensor; act; _≈ᵗ_)
open import Tensor.Legwise using (Zip; end; leg; module Ops)
open Ops +-*-commutativeSemiring using (direct)
open import Tensor.Restriction +-*-commutativeSemiring using (Restricts)
open import Arithmetic.DirectSumFold +-*-commutativeSemiring
  using (foldMaps; added; fold-restricts)

S T : Tensor (2 ∷ [])
S (zero , tt)     = 4
S (suc zero , tt) = 7
S (suc (suc ()) , tt)
T (zero , tt)     = 5
T (suc zero , tt) = 6
T (suc (suc ()) , tt)

one : Zip _+_ (2 ∷ []) (2 ∷ []) (4 ∷ [])
one = leg end

-- The two output coordinates are the entrywise sums 9 and 13.
left-entry : act (foldMaps one) (direct one S T) (zero , tt) ≡ 9
left-entry = refl

right-entry : act (foldMaps one) (direct one S T) (suc zero , tt) ≡ 13
right-entry = refl

sums : act (foldMaps one) (direct one S T) ≈ᵗ λ x → S x + T x
sums = added one S T

-- A leg of dimension zero has no coordinates. The restriction still exists.
Z : Tensor (0 ∷ [])
Z (() , tt)

empty-leg : Restricts (direct (leg {d = 0} end) Z Z) (λ x → Z x + Z x)
empty-leg = fold-restricts (leg {d = 0} end) Z Z

-- No legs: the fold of two scalars is their sum.
scalar : act (foldMaps end) (direct end (λ _ → 3) (λ _ → 4)) tt ≡ 7
scalar = refl
