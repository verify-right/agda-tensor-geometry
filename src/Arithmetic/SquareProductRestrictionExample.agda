{-# OPTIONS --safe --without-K #-}
-- `Arithmetic.SquareProductRestriction` over ℕ: acting by the matrices of a
-- coordinate map reads the tensor at the mapped index, and a legwise product
-- is read at a paired index.
module Arithmetic.SquareProductRestrictionExample where

open import Data.Nat.Base using (ℕ; _+_; _*_)
open import Data.Nat.Properties using (+-*-commutativeSemiring)
open import Data.Fin.Base using (Fin; zero; suc; toℕ)
open import Data.List.Base using (_∷_; [])
open import Data.Product.Base using (_,_)
open import Data.Unit.Base using (tt)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Tensor.Finite +-*-commutativeSemiring using (Tensor; act)
open import Tensor.Legwise using (Zip; leg; end; module Ops)
open Ops +-*-commutativeSemiring using (kron)
open import Arithmetic.SquareProductRestriction +-*-commutativeSemiring
  using (IndexMap; _∷_; []; maps; apply; pairIx)

-- A tensor on one leg of dimension 3 with entries 10, 20, 30.
S : Tensor (3 ∷ [])
S (i , tt) = 10 + 10 * toℕ i

-- Reading Fin 2 into Fin 3 by skipping the first coordinate.
shift : IndexMap (2 ∷ []) (3 ∷ [])
shift = suc ∷ []

-- The restriction by `shift` has entries 20 and 30: `act` is the pullback.
entry₀ : act (maps shift) S (zero , tt) ≡ 20
entry₀ = refl

entry₁ : act (maps shift) S (suc zero , tt) ≡ 30
entry₁ = refl

-- The same entries by `apply`.
pullback : S (apply shift (suc zero , tt)) ≡ 30
pullback = refl

-- A legwise product of two one-leg tensors, read at a paired index.
T : Tensor (2 ∷ [])
T (j , tt) = 5 + toℕ j

z : Zip _*_ (3 ∷ []) (2 ∷ []) (6 ∷ [])
z = leg end

product : kron z S T (pairIx z (suc zero , tt) (suc zero , tt)) ≡ 20 * 6
product = refl
