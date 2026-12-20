{-# OPTIONS --safe --without-K #-}
-- The vector (3, −4) has ℓ₁ norm 7; the sign matrix [[1, −1]] maps it to 7, which attains the bound.
module Arithmetic.SignEntryExample where

open import Algebra.Bundles using (CommutativeRing)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Integer.Base using (ℤ; +_; -[1+_])
import Data.Integer.Properties as ZP
open import Data.List.Base using ([]; _∷_)
open import Data.Product.Base using (_,_)
open import Data.Unit.Base using (tt)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Tensor.Finite (CommutativeRing.commutativeSemiring ZP.+-*-commutativeRing)
  using (Tensor; Maps; []; _∷_; act)
open import Arithmetic.SignEntry using (abs-sum)

v : Tensor (2 ∷ [])
v (zero , tt)     = + 3
v (suc zero , tt) = -[1+ 3 ]

signs : Maps (1 ∷ []) (2 ∷ [])
signs = (λ { zero zero → + 1 ; zero (suc zero) → -[1+ 0 ] }) ∷ []

norm-v : abs-sum v ≡ 7
norm-v = refl

act-v : act signs v (zero , tt) ≡ + 7
act-v = refl
