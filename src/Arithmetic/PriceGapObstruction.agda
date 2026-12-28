{-# OPTIONS --safe --without-K #-}
module Arithmetic.PriceGapObstruction where

open import Arithmetic.PriceGap using (Exp)
open import Arithmetic.Sqrt2Irrational using (no-sqrt2)
open import Data.Rational.Base using (ℚ; _/_; _+_; _*_; 1ℚ)
open import Data.Integer.Base using (+_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong)
open import Relation.Nullary using (¬_)

-- Already the equations at 1/2 and 1 force a rational square root of two.
no-doubling : (f : ℚ → ℚ) (x : ℚ) → x + x ≡ 1ℚ →
  f (x + x) ≡ f x * f x → ¬ (f 1ℚ ≡ 1ℚ + 1ℚ)
no-doubling f x half twice one =
  no-sqrt2 (f x) (trans (sym twice) (trans (cong f half) one))

no-rational-exp : ¬ Exp
no-rational-exp X = no-doubling E h refl (E-add h h) E-one
  where
  open Exp X
  h = (+ 1) / 2
