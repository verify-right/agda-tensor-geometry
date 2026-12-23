{-# OPTIONS --safe --without-K #-}
-- The triangle of Arithmetic.ClipPolygonClippedExample cut by ⟨(1,0),·⟩ ≥ 1.
-- `cut-polygon` returns a polygon whose edges are a rotation of the cut-off
-- walk closed by its chord.
module Arithmetic.ClipPolygonCutExample where

open import Arithmetic.ClipDecomp
open import Arithmetic.ClipPerimeter using (run)
open import Arithmetic.ClipPolygonClippedExample using (T; D; U; p₀; cases)
open import Arithmetic.ClipPolygonCut
open import Arithmetic.ClipPolygonExample using (triangle; u; n)
open import Arithmetic.PolygonNormalize using (dropZero)
open import Arithmetic.PolygonPerimeter using (sumV)
open import Arithmetic.ProjectionChain using (Vec; Polygon; edges; neg)
open import Arithmetic.ConvexSplit using (Point)
open import Data.List.Base using (List; []; _∷_; _++_)
open import Data.Product.Base using (_×_; _,_; ∃)
open import Relation.Binary.PropositionalEquality using (_≡_)

polygon : ClipCases u (n 1) p₀ D U → Set
polygon (cut _ X) = ∃ λ (Q : Polygon) → ∃ λ c → ∃ λ d →
  edges Q ≡ c ++ d × dropZero (run X ++ neg (sumV (run X)) ∷ []) ≡ d ++ c
polygon _ = Polygon

polygon-of : ∀ cs → polygon cs
polygon-of (cut _ X) = cut-polygon T X
polygon-of (inside _ _) = triangle
polygon-of (outside _ _) = triangle

example : polygon cases
example = polygon-of cases
