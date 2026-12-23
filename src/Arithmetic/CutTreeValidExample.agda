{-# OPTIONS --safe --without-K #-}
-- Arithmetic.CutTreeValid is the rational instance of the carrier-generic
-- Arithmetic.CutTreeValidG: both modules expose the same nonnegativity
-- theorem, so a client over ℚ keeps its statements.
module Arithmetic.CutTreeValidExample where

open import Arithmetic.CutTreeValid {2} using (module OnTrees)
open import Arithmetic.CutTreeValidG {2} using (module OnTreesG)
open import Arithmetic.OrderedGroup using (ℚ-group)

-- Same module, up to definitional equality.
open OnTrees using (Valid; nonneg)
