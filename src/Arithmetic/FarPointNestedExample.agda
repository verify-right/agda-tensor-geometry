{-# OPTIONS --safe --without-K #-}
-- Example for Arithmetic.FarPointNested over ℚ.
-- The triangle with edges (2,1), (−2,1), (0,−2) (vertices (0,0), (2,1), (0,2))
-- lies in the square of radius ρ = 3 about (1,1). With t = 7 the hexagon has
-- half perimeter H = 2ρ + 2·5 = 16, and `half-per-bound` gives ½ Per ≤ 16.
-- The inputs of the theorem are checked: non-collinearity, the vertex
-- inclusion and the box bounds. The perimeter itself is not evaluated.
module Arithmetic.FarPointNestedExample where

open import Arithmetic.ConvexSplit using (Point)
open import Arithmetic.FarPointHexagon using (L; R)
open import Arithmetic.FarPointNested
open import Arithmetic.OrderedDomainLength using (module Lengths)
open import Arithmetic.PlanarEdgeSeparation using (NonCollinear)
open import Arithmetic.ProjectionChain using (Vec; Polygon; edges; vertices)
open import Arithmetic.RadicalTowerOrder using (Level; base)
open import Data.Empty using (⊥)
open import Data.Integer.Base using (+_; -[1+_])
open import Data.Nat.Base using (ℕ)
open import Data.Sum.Base using (inj₁)
open import Data.Unit.Base using (tt)
open import Data.List.Base using (List; []; _∷_; _++_)
open import Data.List.Membership.Propositional using (_∈_)
import Data.List.Membership.Propositional.Properties as Mem
open import Data.List.Relation.Unary.Any using (here; there)
import Data.List.Relation.Unary.All as All
open import Data.Product.Base using (_,_; _×_)
open import Data.List.Relation.Unary.AllPairs using (_∷_; [])
open import Data.List.Relation.Unary.All using (_∷_; [])
open import Data.Rational.Base using (ℚ; 0ℚ; _+_; _-_; _≤_; _<_; _/_)
import Data.Rational.Properties as Q
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Relation.Nullary.Decidable using (Dec; toWitness; _×-dec_)

private
  K = Level.K base
  E = Level.embedding base
  open Lengths K E using (IsLenK; mkLen)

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

ρ t cx cy a : ℚ
ρ = + 3 / 1
t = + 7 / 1
cx = + 1 / 1
cy = + 1 / 1
a = + 5 / 1

-- The vertices of the triangle from the origin.
Z : List Vec
Z = vertices (0ℚ , 0ℚ) (edges triangle)

len-4-3 : IsLenK (t - ρ , ρ) a
len-4-3 = mkLen (toWitness {a? = (+ 0 / 1) Q.≤? a} _) refl

0<ρ : 0ℚ < ρ
0<ρ = toWitness {a? = 0ℚ Q.<? ρ} _

ρ<t : ρ < t
ρ<t = toWitness {a? = ρ Q.<? t} _

-- (0,0), (2,1), (0,2) are not collinear: orient = 4.
nc : NonCollinear Z
nc = (0ℚ , 0ℚ) , (n 2 , n 1) , (0ℚ , n 2) , here refl , there (here refl) , there (there (here refl)) , λ ()

-- Z lies in the square of radius ρ about (cx, cy).
Box : Vec → Set
Box (x , y) = (cx - ρ ≤ x × x ≤ cx + ρ) × (cy - ρ ≤ y × y ≤ cy + ρ)

box? : ∀ z → Dec (Box z)
box? (x , y) = ((cx - ρ Q.≤? x) ×-dec (x Q.≤? cx + ρ)) ×-dec ((cy - ρ Q.≤? y) ×-dec (y Q.≤? cy + ρ))

inbox : ∀ {x y} → (x , y) ∈ Z → Box (x , y)
inbox m = All.lookup (toWitness {a? = All.all? box? Z} _) m

-- ½ Per(triangle) ≤ H = ι(2ρ) + a + a, given lengths of the vectors in `needed`.
triangle-bound = half-per-bound K E cx cy ρ t 0<ρ ρ<t {a} len-4-3 triangle (0ℚ , 0ℚ) Z
  inbox (λ m → Mem.∈-++⁺ˡ m) nc
