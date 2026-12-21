{-# OPTIONS --safe --without-K #-}
-- `Arithmetic.SquareTargetLead` over ℚ. One node, n = 0, so every label is 0
-- and the two output pairs are the single matched index. The degree is 0.
-- The leading coefficient and the entry `U` both compute to 1.
module Arithmetic.SquareTargetLeadExample where

open import Algebra.Bundles using (CommutativeRing)
open import Data.Fin.Base using (Fin; zero)
open import Data.List.Base using (List; _∷_; [])
open import Data.List.Relation.Unary.All using ([])
open import Data.Nat.Base using (ℕ; z≤n; s≤s)
open import Data.Product.Base using (_×_; proj₂)
open import Data.Rational.Base using (ℚ; 1ℚ)
open import Data.Rational.Properties using (+-*-commutativeRing; *-identityˡ)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Polynomial.ListRing +-*-commutativeRing using (coeff)
open import Polynomial.UnitNodeVanishing +-*-commutativeRing using (Sep; sep-nil; sep-cons)
open import Arithmetic.SquareWeights +-*-commutativeRing using (Weight)
open import Arithmetic.SquarePairedTarget (CommutativeRing.semiring +-*-commutativeRing) using (U)
open import Arithmetic.SquareTargetLead +-*-commutativeRing

as : List ℚ
as = 1ℚ ∷ []

sep : Sep as
sep = sep-cons [] sep-nil

w : Weight (ℕ × ℕ)
w = record { entry = λ _ → 1ℚ ; inverse = λ _ → 1ℚ ; *-inverse = λ _ → *-identityˡ 1ℚ }

z : Fin 1
z = zero

open At as sep 0 zero refl (s≤s z≤n) w z z z z z z z

-- Degree 0. The coefficient, the entry and 1# are the same value.
hit : coeff expanded 0 ≡ U {q} ix
hit = refl

at-one : coeff expanded 0 ≡ 1ℚ
at-one = refl

-- The same coefficient equation is this instance of `lead`.
hit-lead : coeff expanded 0 ≡ U {q} ix
hit-lead = proj₂ lead
