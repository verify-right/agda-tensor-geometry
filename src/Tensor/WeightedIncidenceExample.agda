{-# OPTIONS --safe --without-K #-}
-- The path and the star on 4 vertices share all 3 edges as a common independent set
-- (both reduced incidence matrices are unimodular, `Algebra.ForestIncidence`).
-- With weights w = (1, 2, 4) dividing q = 4 and cofactors c = (4, 2, 1),
-- T_w restricts to 4·Δ₃ and the witness evaluates by `refl` on the diagonal.
module Tensor.WeightedIncidenceExample where

open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Integer.Base as ℤ using (ℤ; +_)
open import Data.Integer.Properties using (+-*-commutativeRing)
open import Data.List.Base using (_∷_; [])
open import Data.Product.Base using (_,_)
open import Data.Unit.Base using (tt)
open import Data.Maybe.Base using (nothing; just)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Algebra.Bundles using (CommutativeRing)
open import Tensor.Finite (CommutativeRing.commutativeSemiring +-*-commutativeRing)
open import Tensor.Restriction (CommutativeRing.commutativeSemiring +-*-commutativeRing)
open import Algebra.ForestIncidence +-*-commutativeRing
open import Tensor.WeightedIncidence

path star : Forest 3
path = leaf (leaf (leaf empty nothing) (just zero)) (just zero)
star = leaf (leaf (leaf empty nothing) (just zero)) (just (suc zero))

w cm : Fin 3 → ℤ
w zero = + 1
w (suc zero) = + 2
w (suc (suc zero)) = + 4
cm zero = + 4
cm (suc zero) = + 2
cm (suc (suc zero)) = + 1

cw : ∀ e → cm e ℤ.* w e ≡ + 4
cw zero = refl
cw (suc zero) = refl
cw (suc (suc zero)) = refl

R : Restricts (Tw (inc path) (inc star) w) (Δ₃ (+ 4))
R = weighted-restricts-diagonal (inc path) (inc star) w (inv path) (inv star)
      (inv·inc path) (inv·inc star) (+ 4) cm cw

-- Diagonal entry of the restricted tensor.
_ : act (maps R) (Tw (inc path) (inc star) w) (suc zero , suc zero , suc zero , tt) ≡ + 4
_ = refl
