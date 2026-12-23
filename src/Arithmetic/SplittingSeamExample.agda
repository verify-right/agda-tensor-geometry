{-# OPTIONS --safe --without-K #-}
-- Example for Arithmetic.SplittingSeam (types only).
module Arithmetic.SplittingSeamExample where

open import Arithmetic.ConvexSplit using (Point)
open import Arithmetic.CutTree
open import Arithmetic.SplittingChooser
open import Arithmetic.SplittingSeam
open import Data.Fin.Subset using (Subset)
open import Data.Maybe.Base using (Maybe)
open import Data.Vec.Base using (Vec)
open import Data.Nat.Base using (ℕ)

-- The cut chooser whose seam masks are the extremes of Z ∩ line.
tree : ∀ {n} (pts : Vec Point n) (Z : Subset n) → CutTree Z
tree pts = build (chooseSeamCut pts)
