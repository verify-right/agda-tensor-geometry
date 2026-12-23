{-# OPTIONS --safe --without-K #-}
-- Arithmetic.ConvexCalculus in ℚ²: the midpoint of (0,0) and (2,0) is
-- (1,0), obtained by mixing generators, then translated by (0,1).
module Arithmetic.ConvexCalculusExample where

open import Arithmetic.ConvexCalculus
open import Arithmetic.ConvexClipTransport using (QModule)
open import Arithmetic.ConvexClipTransportVec
open import Data.Integer.Base using (+_)
open import Data.List.Base using (List; []; _∷_)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Rational.Base using (ℚ; 0ℚ; 1ℚ; _/_)
import Data.Rational.Properties as Q
open import Data.Vec.Base using (Vec; []; _∷_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

private
  half : ℚ
  half = (+ 1) / 2

  pt2 : ℚ → ℚ → Vec ℚ 2
  pt2 a c = a ∷ c ∷ []

open Calc (ℚ^ 2)

S : Vec ℚ 2 → Set
S p = p ≡ pt2 0ℚ 0ℚ ⊎ p ≡ pt2 (+ 2 / 1) 0ℚ

midpoint : Conv S (pt2 1ℚ 0ℚ)
midpoint = conv-mix {x = pt2 0ℚ 0ℚ} {y = pt2 (+ 2 / 1) 0ℚ} half half
  (Q.nonNegative⁻¹ half) (Q.nonNegative⁻¹ half) refl
  (gen (inj₁ refl)) (gen (inj₂ refl))
