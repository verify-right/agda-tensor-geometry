{-# OPTIONS --safe --without-K #-}
module Arithmetic.SquareActionLeadExample where

open import Data.Fin.Base using (Fin; zero)
open import Data.Nat.Base using (s≤s; z≤n)
open import Data.Product.Base using (_×_; _,_; proj₂)
open import Data.Unit.Base using (⊤; tt)
open import Data.Rational.Base using (1ℚ)
open import Data.Rational.Properties using (+-*-commutativeRing)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Polynomial.ListRing +-*-commutativeRing using (coeff)
open import Arithmetic.SquareTargetLeadExample using (as; sep; w; z)
import Arithmetic.SquareActionCollapse +-*-commutativeRing as Collapse
import Arithmetic.SquareActionLead +-*-commutativeRing as Lead

private
  module X = Collapse.At as sep 0 zero refl (s≤s z≤n) w
  module Y = Lead.At as sep 0 zero refl (s≤s z≤n) w
  ix : Fin 1 × Fin 1 × Fin 1 × Fin 1 × Fin 1 × ⊤
  ix = z , z , z , z , z , tt

-- Compute the constant coefficient of the actual action on one node.
computed : coeff (X.action ix) 0 ≡ 1ℚ
computed = refl

-- Obtain the same value through the general leading-coefficient theorem.
derived : coeff (X.action ix) 0 ≡ 1ℚ
derived = proj₂ (Y.leading ix)
