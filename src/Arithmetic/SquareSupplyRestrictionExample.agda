{-# OPTIONS --safe --without-K #-}
-- q = 2, L = 1 over ℕ, with C = [[0, 2], [3, 5]].
-- At the packed index (h, ℓ) on a and a′, (k, ℓ) on b and b′, and (ℓ, ℓ) at O,
-- the entry of the restricted four-wire tensor is the entry of S.
module Arithmetic.SquareSupplyRestrictionExample where

open import Data.Nat.Base using (ℕ)
open import Data.Nat.Properties using (+-*-commutativeSemiring)
open import Data.Fin.Base using (Fin; zero; suc; combine)
open import Data.List.Base using (_∷_; [])
open import Data.Product.Base using (_,_)
open import Data.Unit.Base using (tt)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Tensor.Finite +-*-commutativeSemiring using (act)
open import Tensor.Index using (Index)
open import Arithmetic.SquareSupplyTensor +-*-commutativeSemiring as Supply
open import Arithmetic.SquareSupplyRestriction +-*-commutativeSemiring as Restr

open Supply.At 2 1 using (S)
open Restr.At 2 1 using (source; maps)

C : Fin 2 → Fin 2 → ℕ
C zero zero = 0
C zero (suc _) = 2
C (suc _) zero = 3
C (suc _) (suc _) = 5

h : Fin 2
h = suc zero

k : Fin 2
k = zero

ℓ : Fin 1
ℓ = zero

ix : Index (2 ∷ 2 ∷ 2 ∷ 2 ∷ 1 ∷ [])
ix = combine h ℓ , combine h ℓ , combine k ℓ , combine k ℓ , combine ℓ ℓ , tt

restricted : act maps (source C) ix ≡ S C ix
restricted = refl
