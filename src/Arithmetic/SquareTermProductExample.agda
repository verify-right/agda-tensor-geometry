{-# OPTIONS --safe --without-K #-}
-- n = 0, one node, every label 0. The constant, the four vertex
-- polynomials and the centre monomial are all the constant 1, and the
-- coefficient of their product in degree 0 is 1.
module Arithmetic.SquareTermProductExample where

open import Algebra.Bundles using (CommutativeRing)
open import Data.Fin.Base using (Fin; zero)
open import Data.List.Base using (List; _∷_; [])
open import Data.List.Relation.Unary.All using ([])
open import Data.Nat.Base using (ℕ; z≤n; s≤s)
open import Data.Product.Base using (_×_)
open import Data.Rational.Base using (ℚ; 1ℚ)
open import Data.Rational.Properties using (+-*-commutativeRing)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Polynomial.ListRing +-*-commutativeRing using (coeff)
open import Polynomial.UnitNodeVanishing +-*-commutativeRing using (Sep; sep-nil; sep-cons)
open import Arithmetic.SquareWeights +-*-commutativeRing using (Weight)
open CommutativeRing +-*-commutativeRing using (*-identityˡ)
open import Arithmetic.SquareTermProduct +-*-commutativeRing

-- One node. The centre row is 0, and 4 · 0 < 1.
as : List ℚ
as = 1ℚ ∷ []

sep : Sep as
sep = sep-cons [] sep-nil

-- Every label, inside the square and outside it, has weight 1.
one : Weight (ℕ × ℕ)
one = record
  { entry     = λ _ → 1ℚ
  ; inverse   = λ _ → 1ℚ
  ; *-inverse = λ _ → *-identityˡ 1ℚ
  }

open At as sep 0 zero refl (s≤s z≤n) one zero zero zero zero zero zero

z : Fin 1
z = zero

-- The single coefficient is 1.
hit : coeff (summand z z z z) 0 ≡ 1ℚ
hit = refl
