{-# OPTIONS --safe --without-K #-}
-- Over ℕ, the injection Fin 2 → Fin 3 sending 0 ↦ 1 and 1 ↦ 2.
-- selection · scatter is the 2×2 identity, and scatter sends (4, 5) to (0, 4, 5).
module Arithmetic.SelectionScatterExample where

open import Algebra.Bundles using (CommutativeSemiring)
open import Data.Nat.Properties using (+-*-commutativeSemiring)
open import Data.Fin.Base using (Fin; zero; suc)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Matrix.Base (CommutativeSemiring.semiring +-*-commutativeSemiring) using (_·_)
open import Arithmetic.SelectionScatter +-*-commutativeSemiring

e : Fin 2 → Fin 3
e zero             = suc zero
e (suc zero)       = suc (suc zero)
e (suc (suc ()))

e-inj : ∀ {i j} → e i ≡ e j → i ≡ j
e-inj {zero}          {zero}             _  = refl
e-inj {zero}          {suc zero}         ()
e-inj {suc zero}      {zero}             ()
e-inj {suc zero}      {suc zero}         _  = refl
e-inj {suc (suc ())}  {j}                _
e-inj {i}             {suc (suc ())}     _

open Injective e e-inj

v : Fin 2 → _
v zero       = 4
v (suc zero) = 5
v (suc (suc ()))

selection-scatter-00 : (selection · scatter) zero zero ≡ 1
selection-scatter-00 = refl

selection-scatter-01 : (selection · scatter) zero (suc zero) ≡ 0
selection-scatter-01 = refl

selection-scatter-11 : (selection · scatter) (suc zero) (suc zero) ≡ 1
selection-scatter-11 = refl

extend-hit-1 : extend v (suc zero) ≡ 4
extend-hit-1 = refl

extend-miss-0 : extend v zero ≡ 0
extend-miss-0 = refl
