{-# OPTIONS --safe --without-K #-}
-- One-point diminishing returns of wL; with Arithmetic.DiminishingFromPair it gives
-- Arithmetic.WListPrice.Diminishing, hence `ListPrice wL` together with `AddPoint`.
open import Arithmetic.ConvexSplit using (Point)
open import Arithmetic.Halving using (DistribOverSum)
open import Arithmetic.LengthHomogeneity using (Homogeneous)
open import Arithmetic.LengthLaws using (LengthLaws)
open import Arithmetic.OrderedGroup using (OrderedAbelianGroup; Scaling)
open import Level using () renaming (zero to lzero)
module Arithmetic.WListPair
  (G : OrderedAbelianGroup lzero lzero) (L : LengthLaws G) (S : Scaling G)
  (D : DistribOverSum G S) (H : Homogeneous G L S)
  (ℓ : Point → OrderedAbelianGroup.Carrier G) (isℓ : ∀ e → LengthLaws.IsLen L e (ℓ e)) where

import Arithmetic.DiminishingFromPair G as DP
import Arithmetic.WListPrice G L S D H ℓ isℓ as WP
open import Arithmetic.ListPrice G using (ListPrice)

PairL : Set
PairL = DP.Pair WP.wL WP.wL-members

pairL→ListPrice : WP.AddPoint → PairL → ListPrice WP.wL
pairL→ListPrice ap pr = WP.wList-ListPrice-dim ap (DP.pair→diminishing WP.wL WP.wL-members pr)
