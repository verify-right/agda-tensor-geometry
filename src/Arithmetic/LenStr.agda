{-# OPTIONS --safe --without-K #-}
-- A length structure: the data the perimeter theorems use.
--
-- The theorems on perimeters of polygons (Arithmetic.PolygonPerimeter,
-- Arithmetic.ClipPerimeter, Arithmetic.PolygonHullWidth) use an ordered abelian
-- group G of lengths with length laws L, scaling S and homogeneity H, and nothing
-- else. `euclid K E` is the structure of Euclidean lengths in an ordered domain K.
module Arithmetic.LenStr where

open import Arithmetic.LengthHomogeneity using (Homogeneous)
open import Arithmetic.LengthLaws using (LengthLaws)
open import Arithmetic.OrderedDomain using (OrderedDomain)
open import Arithmetic.OrderedDomainLength using (Embedding; module Lengths)
open import Arithmetic.OrderedGroup using (OrderedAbelianGroup; Scaling)
open import Level using () renaming (zero to lzero)

record LenStr : Set₁ where
  field
    G : OrderedAbelianGroup lzero lzero
    L : LengthLaws G
    S : Scaling G
    H : Homogeneous G L S

euclid : ∀ K → Embedding K → LenStr
euclid K E = record
  { G = Lengths.group K E ; L = Lengths.lengths K E
  ; S = Lengths.scaling K E ; H = Lengths.homogeneous K E }
