{-# OPTIONS --safe --without-K #-}
-- No finite rational direction average is a Euclidean length (FW-1).
--
-- A function F : ℚ² → ℚ with F(e)² = ‖e‖² at every e does not exist:
-- at e = (1,1) it would square to 2.  In particular the directional
-- average F(e) = Σ_u c_u |u·e| over a finite family of directions u with
-- rational coefficients c_u cannot calibrate every segment, i.e. satisfy
-- F(e) = ‖e‖.  The obstruction is arithmetic (√2 ∉ ℚ); the strict
-- convexity argument (the Euclidean norm is strictly convex, F is
-- piecewise linear) covers real coefficients too but needs a norm
-- realisation and is not formalised here.
module Arithmetic.NoFiniteAverage where

open import Data.List.Base using (List; []; _∷_)
open import Data.Product.Base using (_×_; _,_)
open import Data.Rational.Base as Q using (ℚ; 0ℚ; 1ℚ; _+_; _*_; ∣_∣)
open import Data.Empty using (⊥)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Arithmetic.ConvexSplit using (Point)
open import Arithmetic.EuclidLength using (IsLength; norm²; dot; module IsLength)
open import Arithmetic.Sqrt2Irrational using (no-sqrt2)

-- No rational-valued function is a length function on ℚ².
no-rational-length : ∀ (F : Point → ℚ) → (∀ e → IsLength e (F e)) → ⊥
no-rational-length F len = no-sqrt2 (F (1ℚ , 1ℚ)) (IsLength.square (len (1ℚ , 1ℚ)))

-- F(e) = Σ_u c_u |u·e|.
directional-average : List (Point × ℚ) → Point → ℚ
directional-average []             e = 0ℚ
directional-average ((u , c) ∷ cs) e = c * ∣ dot u e ∣ + directional-average cs e

-- FW-1: no finite direction average is segment-calibrated.
no-finite-average : ∀ U → (∀ e → IsLength e (directional-average U e)) → ⊥
no-finite-average U = no-rational-length (directional-average U)
