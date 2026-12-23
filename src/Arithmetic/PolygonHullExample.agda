{-# OPTIONS --safe --without-K #-}
-- Arithmetic.PolygonHull on the unit square: the hull of the walk of
-- square ⊞ square from (0,0) is the sum of the two square hulls.
module Arithmetic.PolygonHullExample where

open import Arithmetic.ConvexCalculus using (module Calc)
open import Arithmetic.ConvexClipTransport using (QModule)
open import Arithmetic.PolygonHull
open import Arithmetic.PolygonSum using (_⊞_)
open import Arithmetic.ProjectionChain using (Vec; vertices; edges)
open import Arithmetic.ProjectionChainExample using (square; zero)
open import Arithmetic.WalkTelescope using (QPlane)
open import Arithmetic.Zonogon using (∈L)
open import Data.Product.Base using (_×_; _,_; ∃)
open import Relation.Binary.PropositionalEquality using (_≡_)
open QModule QPlane using (_⊕_)
open Calc QPlane using (Conv)

origin : Vec
origin = zero , zero

sum-in-hull : ∀ {x y} → Conv (∈L (vertices origin (edges square))) x → Conv (∈L (vertices origin (edges square))) y →
  Conv (∈L (vertices (origin ⊕ origin) (edges (square ⊞ square)))) (x ⊕ y)
sum-in-hull = hull-⊞⁺ square square origin origin

hull-splits : ∀ {z} → Conv (∈L (vertices (origin ⊕ origin) (edges (square ⊞ square)))) z →
  ∃ λ x → ∃ λ y → Conv (∈L (vertices origin (edges square))) x × Conv (∈L (vertices origin (edges square))) y × x ⊕ y ≡ z
hull-splits = hull-⊞⁻ square square origin origin
