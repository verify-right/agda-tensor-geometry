{-# OPTIONS --safe --without-K #-}
-- Examples for Arithmetic.PlanarHullDec and Arithmetic.BarycentricDec
-- (types only: no rational evaluation).
module Arithmetic.PlanarHullDecExample where

open import Arithmetic.BarycentricDec using (Bary; bary?)
open import Arithmetic.ConvexSplit using (Point)
open import Arithmetic.Orientation using (orient)
open import Arithmetic.PlanarHull using (InHull)
open import Arithmetic.PlanarHullDec using (dec)
open import Data.List.Base using (List; _∷_; [])
open import Data.Rational.Base using (ℚ; 0ℚ)
open import Relation.Nullary.Decidable using (Dec)
open import Relation.Binary.PropositionalEquality using (_≡_)
open import Relation.Nullary.Negation.Core using (¬_)

-- Decide whether x lies in the convex hull of four points.
quad : ∀ (a b c d x : Point) → Dec (InHull (a ∷ b ∷ c ∷ d ∷ []) x)
quad a b c d x = dec (a ∷ b ∷ c ∷ d ∷ []) x

-- Decide membership in a nondegenerate triangle by Cramer's rule.
tri : ∀ (p q r x : Point) → ¬ orient p q r ≡ 0ℚ → Dec (Bary p q r x)
tri = bary?
