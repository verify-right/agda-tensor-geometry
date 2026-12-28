{-# OPTIONS --safe --without-K #-}
-- `Tensor.Reindex` and `Tensor.Legwise.pairIx` over ℕ: acting by the matrices of a
-- coordinate map reads the tensor at the mapped index, and a legwise product
-- is read at a paired index.
module Tensor.ReindexExample where

open import Data.Nat.Base using (ℕ; _+_; _*_)
open import Data.Nat.Properties using (+-*-commutativeSemiring)
open import Data.Fin.Base using (Fin; zero; suc; toℕ)
open import Data.List.Base using (_∷_; [])
open import Data.Product.Base using (_,_)
open import Data.Unit.Base using (tt)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Tensor.Finite +-*-commutativeSemiring using (Tensor; act)
open import Tensor.Legwise using (Zip; leg; end; pairIx; module Ops)
open Ops +-*-commutativeSemiring using (kron)
open import Tensor.Reindex +-*-commutativeSemiring using (Legs; _∷_; []; graph; at)

-- A tensor on one leg of dimension 3 with entries 10, 20, 30.
S : Tensor (3 ∷ [])
S (i , tt) = 10 + 10 * toℕ i

-- Reading Fin 2 into Fin 3 by skipping the first coordinate.
shift : Legs (2 ∷ []) (3 ∷ [])
shift = suc ∷ []

-- The restriction by `shift` has entries 20 and 30: `act` is the pullback.
entry₀ : act (graph shift) S (zero , tt) ≡ 20
entry₀ = refl

entry₁ : act (graph shift) S (suc zero , tt) ≡ 30
entry₁ = refl

-- The same entry by `at`.
pullback : S (at shift (suc zero , tt)) ≡ 30
pullback = refl

-- A legwise product of two one-leg tensors, read at a paired index.
T : Tensor (2 ∷ [])
T (j , tt) = 5 + toℕ j

z : Zip _*_ (3 ∷ []) (2 ∷ []) (6 ∷ [])
z = leg end

product : kron z S T (pairIx z (suc zero , tt) (suc zero , tt)) ≡ 20 * 6
product = refl
