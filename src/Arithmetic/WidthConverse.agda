{-# OPTIONS --safe --without-K #-}
-- `WidthHyp.ConverseT` for the width wL: its only field, `between-conv`, is `WidthConverseAt.between-conv-at`.
open import Arithmetic.ConvexSplit using (Point)
open import Arithmetic.Halving using (DistribOverSum)
open import Arithmetic.LengthHomogeneity using (Homogeneous)
open import Arithmetic.LengthLaws using (LengthLaws)
open import Arithmetic.OrderedGroup using (OrderedAbelianGroup; Scaling)
open import Data.Product.Base using (∃)
open import Level using () renaming (zero to lzero)
module Arithmetic.WidthConverse
  (G : OrderedAbelianGroup lzero lzero) (L : LengthLaws G) (S : Scaling G)
  (D : DistribOverSum G S) (H : Homogeneous G L S)
  (ℓ : Point → OrderedAbelianGroup.Carrier G) (isℓ : ∀ e → LengthLaws.IsLen L e (ℓ e))
  (total : ∀ v → ∃ λ a → LengthLaws.IsLen L v a) where

import Arithmetic.WidthHyp G L S D H ℓ isℓ total as WH
import Arithmetic.WidthConverseAt G L S D H ℓ isℓ total as WCA
import Arithmetic.WListPrice G L S D H ℓ isℓ as WP

module _ (AP : WP.AddPoint) (SB : WP.Sub) where
  opaque
    unfolding WH.ConverseT
    converse-wL : WH.ConverseT AP SB
    converse-wL W = record { between-conv = WCA.between-conv-at AP SB W }
