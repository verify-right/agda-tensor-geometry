{-# OPTIONS --safe --without-K #-}
-- A nonzero natural entry survives the first two legwise powers.
module Arithmetic.NonzeroTensorPowerExample where

open import Data.Fin.Base using (zero; suc)
open import Data.List.Base using ([] ; _∷_)
open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Nat.Properties using (+-*-commutativeSemiring; m*n≡0⇒m≡0∨n≡0)
open import Data.Product.Base using (_,_; proj₁)
open import Data.Unit.Base using (tt)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Relation.Nullary using (¬_)
open import Tensor.Finite +-*-commutativeSemiring using (Tensor)
open import Tensor.Legwise using (module Ops)
open Ops +-*-commutativeSemiring using (power)
open import Arithmetic.NonzeroTensorPower +-*-commutativeSemiring

T : Tensor (2 ∷ [])
T (zero , tt) = 3
T (suc _ , tt) = 0

three : ¬ (T (zero , tt) ≡ 0)
three ()

open Powers (λ x y eq → m*n≡0⇒m≡0∨n≡0 x {y} eq)

first : power T 1 (proj₁ (powered T (zero , tt) three 0)) ≡ 3
first = refl

second : power T 2 (proj₁ (powered T (zero , tt) three 1)) ≡ 9
second = refl
