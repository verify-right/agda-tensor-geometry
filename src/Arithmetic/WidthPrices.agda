{-# OPTIONS --safe --without-K #-}
-- `WidthHyp.PricesT` for the width wL, given strict segments for the length `L`:
-- `hull-geom` and `between-geom` come from `WidthGeomAt`, `price` from `WidthPriceAt`.
open import Arithmetic.ConvexSplit using (Point)
open import Arithmetic.Halving using (DistribOverSum)
open import Arithmetic.LengthHomogeneity using (Homogeneous)
open import Arithmetic.LengthLaws using (LengthLaws)
open import Arithmetic.OrderedGroup using (OrderedAbelianGroup; Scaling)
open import Data.Product.Base using (∃)
open import Level using () renaming (zero to lzero)
module Arithmetic.WidthPrices
  (G : OrderedAbelianGroup lzero lzero) (L : LengthLaws G) (S : Scaling G)
  (D : DistribOverSum G S) (H : Homogeneous G L S)
  (ℓ : Point → OrderedAbelianGroup.Carrier G) (isℓ : ∀ e → LengthLaws.IsLen L e (ℓ e))
  (total : ∀ v → ∃ λ a → LengthLaws.IsLen L v a) where

import Arithmetic.WidthHyp G L S D H ℓ isℓ total as WH
import Arithmetic.WidthGeomAt G L S D H ℓ isℓ total as WGA
import Arithmetic.WidthPriceAt G L S D H ℓ isℓ total as WPA
import Arithmetic.WListPrice G L S D H ℓ isℓ as WP

module _ (SS : WGA.StrictSegments) (AP : WP.AddPoint) (SB : WP.Sub) where
  opaque
    unfolding WH.PricesT
    prices-wL : WH.PricesT AP SB
    prices-wL W = record
      { hull-geom = WGA.hull-geom-at SS AP SB W
      ; between-geom = WGA.between-geom-at SS AP SB W
      ; price = WPA.price-at AP SB W _ _
      }
