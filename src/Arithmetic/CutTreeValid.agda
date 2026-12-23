{-# OPTIONS --safe --without-K #-}
-- Nonnegativity of e along the A.9 cut tree.
--
-- Eto, The Integers We Thought We Knew, Lemma A.9 and Lemma A.8:
-- https://hexagonmath.org/pdf/2612.04265v1#page=45
-- For a node Z with cut c, Lemma A.8 gives e(Z⁺) + e(Z⁻) ≤ e(Z), and
-- Corollary A.4(c) with Theorem A.6(a) give e(Z±) = e(Y±). `Node c` lists
-- exactly the facts a node needs beyond the combinatorics of
-- Arithmetic.CutTree: the fields of Arithmetic.FiniteHullBound.CutWitness,
-- the seam extremes E ⊆ K, Y± nonempty, every site of Z± in the hull of Y±,
-- and w Z± = w Y± (Theorem A.6(a)).
--
-- Proved here: δ Z± = δ Y± from the hull facts (`e-hull`), the split
-- e(Y⁺) + e(Y⁻) ≤ e(Z) (`node-split`), and e ≥ 0 at the root of a
-- valid tree (`nonneg`).
open import Data.Nat.Base using (ℕ)
module Arithmetic.CutTreeValid {n : ℕ} where

-- The rational case of Arithmetic.CutTreeValidG.
open import Arithmetic.CutTreeValidG {n} using (module OnTreesG)
open import Arithmetic.OrderedGroup using (ℚ-group)

module OnTrees = OnTreesG ℚ-group
