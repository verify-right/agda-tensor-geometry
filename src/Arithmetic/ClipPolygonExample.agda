{-# OPTIONS --safe --without-K #-}
-- The triangle with edges (2,1), (−2,1), (0,−2) from the origin, cut by
-- ⟨(1,0),·⟩ ≥ 1. The polygon is cut, the clipped walk has taxicab perimeter 4
-- and the polygon has perimeter 8.
module Arithmetic.ClipPolygonExample where

open import Arithmetic.ClipDecomp
open import Arithmetic.ClipPolygon
open import Arithmetic.ClipRotate using (Rotation; rotation)
open import Arithmetic.L1Length
open import Arithmetic.OrderedGroup using (ℚ-group; ℚ-scaling)
open import Arithmetic.ProjectionChain using (Polygon)
open import Data.Integer.Base using (+_; -[1+_])
open import Data.List.Base using (_∷_; [])
open import Data.List.Relation.Unary.All using (_∷_; [])
open import Data.List.Relation.Unary.AllPairs using (_∷_; [])
open import Data.Nat.Base using (ℕ)
open import Data.Product.Base using (_×_; _,_; proj₂)
open import Data.Rational.Base using (ℚ; _/_; 0ℚ; _<_; _≤_)
import Data.Rational.Properties as Q
open import Data.Sum.Base using (inj₁)
open import Data.Unit.Base using (tt)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Relation.Nullary.Decidable using (toWitness)

n m : ℕ → ℚ
n k = (+ k) / 1
m k = -[1+ k ] / 1

private
  lt : 0ℚ < n 1
  lt = toWitness {a? = 0ℚ Q.<? n 1} tt
  lt₂ : 0ℚ < n 2
  lt₂ = toWitness {a? = 0ℚ Q.<? n 2} tt
  nn : 0ℚ ≤ n 4
  nn = toWitness {a? = 0ℚ Q.≤? n 4} tt

triangle : Polygon
triangle = record
  { up = (n 2 , n 1) ∷ (m 1 , n 1) ∷ []
  ; lo = (0ℚ , m 1) ∷ []
  ; up-upper = inj₁ lt ∷ inj₁ lt ∷ []
  ; up-sorted = (nn ∷ []) ∷ [] ∷ []
  ; lo-upper = inj₁ lt₂ ∷ []
  ; lo-sorted = [] ∷ []
  ; closed = refl
  }

u : ℚ × ℚ
u = n 1 , 0ℚ

origin : ℚ × ℚ
origin = 0ℚ , 0ℚ

cases : ClipCases u (n 1) (start triangle u origin)
          (Rotation.D (rotation triangle u)) (Rotation.U (rotation triangle u))
cases = polygon-clip triangle u (n 1) origin

perimeters : ClipCases u (n 1) (start triangle u origin)
          (Rotation.D (rotation triangle u)) (Rotation.U (rotation triangle u)) → ℚ × ℚ
perimeters (cut _ X) =
  let _ , pc , po , _ = polygon-clip-perimeter ℚ-group ℓ¹ ℚ-scaling ℓ¹-homogeneous ℓ¹-total triangle u (n 1) origin X
  in pc , po
perimeters _ = 0ℚ , 0ℚ

clipped-and-original : perimeters cases ≡ (n 4 , n 8)
clipped-and-original = refl
