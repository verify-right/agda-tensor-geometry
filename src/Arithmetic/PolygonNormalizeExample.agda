{-# OPTIONS --safe --without-K #-}
-- Counterexample: sorting the edges of an arbitrary closed walk by angle
-- does not preserve its hull. The walk (0,0)→(1,0)→(0,0)→(0,1)→(0,0) stays in
-- the half-plane x + y ≤ 1. Its four edges sorted by angle are the edges of
-- the unit square, which has the vertex (1,1).
module Arithmetic.PolygonNormalizeExample where

open import Arithmetic.ProjectionChain using (Polygon; vertices; edges; Vec)
open import Data.List.Base using (List; []; _∷_; _++_)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.List.Relation.Unary.AllPairs using (AllPairs; []; _∷_)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Product.Base using (_,_)
open import Data.Rational.Base using (ℚ; 0ℚ; 1ℚ; _+_; _≤_; -_)
import Data.Rational.Properties as Q
open import Data.Sum.Base using (inj₁; inj₂)
open import Data.Unit.Base using (tt)
open import Data.Bool.Base using (T)
open import Relation.Nullary.Decidable using (⌊_⌋)
open import Data.Empty using (⊥)
open import Relation.Binary.PropositionalEquality using (refl)
open import Relation.Nullary.Decidable using (toWitness)

-- The closed walk: out, back, up, down.
walk : List Vec
walk = (1ℚ , 0ℚ) ∷ (- 1ℚ , 0ℚ) ∷ (0ℚ , 1ℚ) ∷ (0ℚ , - 1ℚ) ∷ []

-- Its edges sorted by angle.
squareP : Polygon
squareP = record
  { up = (1ℚ , 0ℚ) ∷ (0ℚ , 1ℚ) ∷ []
  ; lo = (- 1ℚ , 0ℚ) ∷ (0ℚ , - 1ℚ) ∷ []
  ; up-upper = inj₂ (refl , pos) ∷ inj₁ pos ∷ []
  ; up-sorted = (nn ∷ []) ∷ [] ∷ []
  ; lo-upper = inj₂ (refl , pos) ∷ inj₁ pos ∷ []
  ; lo-sorted = (nn ∷ []) ∷ [] ∷ []
  ; closed = refl
  }
  where
  pos = toWitness {a? = 0ℚ Q.<? 1ℚ} tt
  nn = toWitness {a? = 0ℚ Q.≤? 1ℚ} tt

-- Every vertex of the walk from the origin satisfies x + y ≤ 1.
walk-vertices : All (λ { (x , y) → x + y ≤ 1ℚ }) (vertices (0ℚ , 0ℚ) walk)
walk-vertices = d (0ℚ + 0ℚ) ∷ d (1ℚ + 0ℚ) ∷ d (0ℚ + 0ℚ) ∷ d (0ℚ + 1ℚ) ∷ d (0ℚ + 0ℚ) ∷ []
  where
  d : ∀ s → {{_ : T ⌊ s Q.≤? 1ℚ ⌋}} → s ≤ 1ℚ
  d s {{t}} = toWitness t

-- The sorted polygon has the vertex (1,1), where x + y = 2.
corner : (1ℚ , 1ℚ) ∈ vertices (0ℚ , 0ℚ) (edges squareP)
corner = there (there (here refl))

corner-outside : (1ℚ + 1ℚ) ≤ 1ℚ → ⊥
corner-outside h = Q.≤⇒≯ h (toWitness {a? = 1ℚ Q.<? (1ℚ + 1ℚ)} tt)
