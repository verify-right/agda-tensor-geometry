{-# OPTIONS --safe --without-K #-}
-- The polygon of the points (0,0), (2,0), (0,1): the projected edge sum is
-- twice the width in direction (1,0), computed by refl.
module Arithmetic.HullPolygonClientExample where

open import Arithmetic.HullPolygon using (HullRep; hullPolygon)
open import Arithmetic.HullPolygonClient
open import Arithmetic.ParallelUnique using (A)
open import Arithmetic.ProjectionChain using (edges)
open import Data.Integer.Base using (+_)
open import Data.List.Base using (_∷_; [])
open import Data.Rational.Base using (ℚ; 0ℚ; 1ℚ; _/_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

open import Data.Nat.Base using (ℕ)
open import Data.Product.Base using (_,_)

q : ℕ → ℚ
q n = (+ n) / 1


-- Σ |⟨(1,0),eᵢ⟩| = 2·2 over the edges of the hull polygon.
edge-sum : A (1ℚ , 0ℚ) (edges (HullRep.poly (HullClient.rep (hullClient (0ℚ , 0ℚ) ((q 2 , 0ℚ) ∷ (0ℚ , 1ℚ) ∷ []))))) ≡ q 4
edge-sum = refl
