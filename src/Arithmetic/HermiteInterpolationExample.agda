{-# OPTIONS --safe --without-K #-}
-- Hermite data over ℤ: value 5 and slope 7 at 0 (multiplicity 2), value 3 at 1 (multiplicity 1).
-- `hermite` returns a polynomial of degree < 3 with these jets (`result`). Its normal form is not displayed: the
-- ring operations of `Polynomial.ListRing.Propositional.Ring` are record projections. The checks at the end run `hermite`
-- itself (the witness producer) and read off its Taylor coefficients; the hand-computed interpolant 5 + 7X − 9X² is a
-- separate supplied witness.
module Arithmetic.HermiteInterpolationExample where

open import Data.Nat.Base using (ℕ)
open import Data.List.Base using (List; []; _∷_)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Data.Integer.Base using (ℤ; +_; -_)
import Data.Integer.Properties as ZP
open import Data.List.Relation.Unary.All using (All) renaming (_∷_ to _∷ᴬ_; [] to []ᴬ)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Arithmetic.HermiteInterpolation ZP.+-*-isCommutativeRing
open import Polynomial.ListRing.Propositional ZP.+-*-isCommutativeRing using (Poly; coeff)
open import Polynomial.ListTaylor.Propositional ZP.+-*-isCommutativeRing using (taylor)

nodes : List Node
nodes = (+ 0 , 2) ∷ (+ 1 , 1) ∷ []

sep : Sep nodes
sep = sep-cons (((- + 1) , refl) ∷ᴬ []ᴬ) (sep-cons []ᴬ sep-nil)

jetdata : ℤ → Poly
jetdata (+ 0) = + 5 ∷ + 7 ∷ []
jetdata _ = + 3 ∷ []

result : Poly
result = proj₁ (hermite nodes sep jetdata)

-- The interpolant 5 + 7X − 9X² of degree < 3 = Mass nodes, and its Taylor data (checked by evaluation).
expected : Poly
expected = + 5 ∷ + 7 ∷ (- + 9) ∷ []

at0 : (coeff (taylor (+ 0) expected) 0 ≡ + 5) × (coeff (taylor (+ 0) expected) 1 ≡ + 7)
at0 = refl , refl

at1 : coeff (taylor (+ 1) expected) 0 ≡ + 3
at1 = refl

------------------------------------------------------------------------
-- Executing the witness producer: the polynomial returned by `hermite` (not a hand-computed one) is evaluated at
-- the nodes and its Taylor coefficients at the nodes are read off. These checks run `hermite` on the data above.
result-at0 : coeff (taylor (+ 0) result) 0 ≡ + 5
result-at0 = refl

result-at0′ : coeff (taylor (+ 0) result) 1 ≡ + 7
result-at0′ = refl

result-at1 : coeff (taylor (+ 1) result) 0 ≡ + 3
result-at1 = refl
