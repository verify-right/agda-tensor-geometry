{-# OPTIONS --safe --without-K #-}
-- The unit square cut in direction u = (1,0): the window
-- D′ = [(−1,0)], ch = (0,−1), U′ = [(1,0),(0,1)] is closed and angle-sorted,
-- and `polygonize` returns a polygon whose edges are a rotation of the window.
-- A zero edge in the window is dropped.
module Arithmetic.ClipPolygonizeExample where

open import Arithmetic.ClipChordPosition using (along)
open import Arithmetic.ClipPolygonize using (polygonize)
open import Arithmetic.ClipZeroOrder using (UOrd; DOrd)
open import Arithmetic.PolygonNormalize using (dropZero)
open import Arithmetic.ProjectionChain using (Vec; Sorted; dot; Polygon; edges)
open import Data.List.Base using (List; []; _∷_; _++_)
open import Data.List.Relation.Unary.All using (All)
import Data.List.Relation.Unary.All as All
open import Data.List.Relation.Unary.AllPairs using (AllPairs; []; _∷_)
open import Data.Product.Base using (_×_; _,_; ∃; proj₁; proj₂)
open import Data.Rational.Base using (ℚ; 0ℚ; 1ℚ; -_; _≤_; _<_)
import Data.Rational.Properties as Q
open import Data.Unit.Base using (tt)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Relation.Nullary.Decidable using (toWitness)

u ch : Vec
u = 1ℚ , 0ℚ
ch = 0ℚ , - 1ℚ

D′ U′ : List Vec
D′ = (- 1ℚ , 0ℚ) ∷ (0ℚ , 0ℚ) ∷ []
U′ = (1ℚ , 0ℚ) ∷ (0ℚ , 1ℚ) ∷ []

0<n : 0ℚ < dot u u
0<n = toWitness {a? = 0ℚ Q.<? dot u u} tt

window : ∃ λ (Q : Polygon) → ∃ λ c → ∃ λ d → edges Q ≡ c ++ d × dropZero (D′ ++ ch ∷ U′) ≡ d ++ c
window = polygonize u D′ U′ ch 0<n
  (toWitness {a? = dot u (- 1ℚ , 0ℚ) Q.≤? 0ℚ} tt All.∷ toWitness {a? = dot u (0ℚ , 0ℚ) Q.≤? 0ℚ} tt All.∷ All.[])
  (toWitness {a? = 0ℚ Q.≤? dot u (1ℚ , 0ℚ)} tt All.∷ toWitness {a? = 0ℚ Q.≤? dot u (0ℚ , 1ℚ)} tt All.∷ All.[])
  refl (toWitness {a? = 0ℚ Q.≤? along u ch} tt)
  ((toWitness {a? = 0ℚ Q.≤? _} tt All.∷ All.[]) ∷ All.[] ∷ [])
  (((λ ()) All.∷ All.[]) ∷ All.[] ∷ [])
  ((toWitness {a? = 0ℚ Q.≤? _} tt All.∷ All.[]) ∷ All.[] ∷ [])
  (((λ ()) All.∷ All.[]) ∷ All.[] ∷ [])
  (toWitness {a? = 0ℚ Q.≤? _} tt All.∷ toWitness {a? = 0ℚ Q.≤? _} tt All.∷ All.[])
  (toWitness {a? = 0ℚ Q.≤? _} tt All.∷ toWitness {a? = 0ℚ Q.≤? _} tt All.∷ All.[])
  refl

-- The zero edge is dropped: the rotated window has four edges.
four-edges : dropZero (D′ ++ ch ∷ U′) ≡ (- 1ℚ , 0ℚ) ∷ ch ∷ (1ℚ , 0ℚ) ∷ (0ℚ , 1ℚ) ∷ []
four-edges = refl
