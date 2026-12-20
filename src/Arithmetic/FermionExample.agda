{-# OPTIONS --safe --without-K #-}
module Arithmetic.FermionExample where

open import Data.Integer.Base using (+_; -[1+_]; _+_)
open import Data.Integer.Properties using (+-*-commutativeRing)
open import Algebra.Bundles using (CommutativeRing)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Product.Base using (_,_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Arithmetic.Crossing (CommutativeRing.commutativeSemiring +-*-commutativeRing)
open import Arithmetic.FermionCrossing +-*-commutativeRing 2 1

-- The two possible intermediate states are the full pair and the vacuum.
two-modes : Works {m = 2} {n = 2} {r = 1} {s = 1} upper lower
two-modes = crossing

private
  exchange : Quad 2 2
  exchange = (zero , suc zero) , suc zero , zero

sign : eval upper exchange ≡ -[1+ 0 ]
sign = refl

vacuum : eval lower (rev exchange) ≡ + 1
vacuum = refl

cancel : eval upper exchange + eval lower (rev exchange) ≡ + 0
cancel = refl
