{-# OPTIONS --safe --without-K #-}
-- The node of the Lemma A.9 cut tree (Eto, The Integers We Thought We Knew, Lemma A.9,
-- https://hexagonmath.org/pdf/2612.04265v1#page=45).
--
-- For p ≠ q in Z and points a, b of Z strictly on the two sides of the line of (p, q), the node
-- cuts Z along that line: E = the crossings of the line with conv Z, and the pieces
-- Y⁺ = open⁺ Z ++ E, Y⁻ = open⁻ Z ++ E. Unlike the edge cut (Arithmetic.EdgeCutGeometry.mk-cut)
-- it cuts Z, not Z ++ E, and p, q are points of Z, so
--   `node-Y⁺<`, `node-Y⁻<`:  |Y±| < |Z|   (Arithmetic.PointCutTree.PCut.Y⁺<),
-- which is the measure of the induction on |Z|.
--
-- `A9Leaf`: the sets the induction cannot cut. `A9Remaining` lists what is not proved: that a
-- nonempty Z with no such node is a leaf (collinear or with at most three points), and the
-- NodeGeomHyp of the node (the proof of Arithmetic.EdgeCutNodeHyp, with L = Z in place of Z ++ E).
module Arithmetic.A9Node where

open import Arithmetic.ConvexSplit using (Point)
open import Arithmetic.CutMasks using (⊕; 0s; ⊖)
open import Arithmetic.EdgeCutGeometry
open import Arithmetic.Orientation using (orient; orient-same₂; orient-same₃)
open import Arithmetic.PointCutTree using (PCut)
open import Data.Empty using (⊥)
open import Data.Product.Base using (∃)
open import Data.Sum.Base using (_⊎_)
open import Data.List.Base using (List; []; _∷_; length)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.All using (_∷_; [])
open import Data.Nat.Base using (_<_; s≤s; z≤n)
open import Data.Rational.Base using (ℚ; 0ℚ) renaming (_<_ to _<ℚ_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym)

-- The A.9 node of Z along the line of p ≠ q in Z, with seam the given crossings.
mk-cutZ : ∀ {p q Z a b} (cr : Crossings p q Z) → p ∈ Z → q ∈ Z → (p ≡ q → ⊥) →
  a ∈ Z → 0ℚ <ℚ orient p q a → b ∈ Z → orient p q b <ℚ 0ℚ → PCut Z
mk-cutZ {p} {q} {Z} {a} {b} cr p∈ q∈ p≢q a∈ a⁺ b∈ b⁻ = record
  { sg = edgeSign p q
  ; E = E
  ; E≤2 = s≤s (s≤s z≤n)
  ; E-line = 0-sign _ (sym on₁) ∷ 0-sign _ (sym on₂) ∷ []
  ; p = p
  ; q = q
  ; p≢q = p≢q
  ; p∈ = p∈
  ; q∈ = q∈
  ; p-line = 0-sign _ (sym (orient-same₂ p q))
  ; q-line = 0-sign _ (sym (orient-same₃ p q))
  ; a = a
  ; b = b
  ; a∈ = a∈
  ; b∈ = b∈
  ; a⁺ = ⊕-sign _ a⁺
  ; b⁻ = ⊖-sign _ b⁻
  }
  where open Crossings cr

-- The measure decreases on both pieces: Arithmetic.PointCutTree.Y⁺< and Y⁻< apply to `mk-cutZ`.

-- Z has no A.9 node: no line through two points of Z has points of Z strictly on both sides.
NoNode : List Point → Set
NoNode Z = ∀ {p q a b} → p ∈ Z → q ∈ Z → a ∈ Z → b ∈ Z → (p ≡ q → ⊥) →
  0ℚ <ℚ orient p q a → orient p q b <ℚ 0ℚ → ⊥

Collinear : List Point → Set
Collinear Z = ∀ {x y z} → x ∈ Z → y ∈ Z → z ∈ Z → orient x y z ≡ 0ℚ

-- At most three distinct points.
AtMost3 : List Point → Set
AtMost3 Z = ∃ λ u → ∃ λ v → ∃ λ w → ∀ {x} → x ∈ Z → x ≡ u ⊎ x ≡ v ⊎ x ≡ w

-- The leaves of the A.9 tree (A.6(b): e = 0 on these sets).
Leaf : List Point → Set
Leaf Z = Collinear Z ⊎ AtMost3 Z

-- What is not proved: a nonempty Z without a node is a leaf (checked for subsets of a 4×4 grid
-- with 4 and 5 points; a plane-geometry statement about orient-signs of four points), and the node
-- facts for `mk-cutZ`.
record A9Remaining : Set where
  field
    leaf-classification : ∀ {Z x} → x ∈ Z → NoNode Z → Leaf Z
