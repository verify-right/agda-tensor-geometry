{-# OPTIONS --safe --without-K #-}
-- The triangle (2,0), (−2,1), (0,−2) cut by x ≥ 1 in direction u = (1,0)
-- (Arithmetic.ClipDecompExample). The chord runs from (1,1/2) to (1,−1/2), so
-- along u (Σ run) = 1 ≥ 0 (u₂ = 0, u₁ = 1, Σ run = (0,−1)).
module Arithmetic.ClipChordSideExample where

open import Arithmetic.ClipChordPosition using (along)
open import Arithmetic.ClipChordSide
open import Arithmetic.ClipDecomp
open import Arithmetic.ClipDecompExample using (u; D; U; p₀; fall; rise; cases; n)
open import Arithmetic.ClipPerimeter using (run)
open import Arithmetic.ClipZeroOrder using (UOrd)
open import Arithmetic.PolygonPerimeter using (sumV)
open import Arithmetic.ProjectionChain using (Sorted)
open import Data.List.Relation.Unary.AllPairs using (AllPairs; []; _∷_)
open import Data.List.Relation.Unary.All using (All)
import Data.List.Relation.Unary.All as All
open import Data.Rational.Base using (ℚ; 0ℚ; _≤_)
import Data.Rational.Properties as Q
open import Data.Unit.Base using (⊤; tt)
open import Relation.Nullary.Decidable using (toWitness)

sD : AllPairs Sorted D
sD = (toWitness {a? = 0ℚ Q.≤? _} tt All.∷ All.[]) ∷ (All.[] ∷ [])


sU : AllPairs Sorted U
sU = All.[] ∷ []

oU : AllPairs (UOrd u) U
oU = All.[] ∷ []

side : ClipCases u (n 1) p₀ D U → Set
side (cut _ X) = 0ℚ ≤ along u (sumV (run X))
side _ = ⊤

chord-ok : ∀ cs → side cs
chord-ok (cut _ X) = chord-side fall rise sD sU oU X
chord-ok (inside _ _) = tt
chord-ok (outside _ _) = tt

-- For this cut the chord is the segment from (1,1/2) to (1,−1/2), so h = 1.
example : side cases
example = chord-ok cases
