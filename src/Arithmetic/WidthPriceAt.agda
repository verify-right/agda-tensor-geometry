{-# OPTIONS --safe --without-K #-}
-- Field `price` of EuclideanPriceLaws for the width wL, over the universe of any list W.
open import Arithmetic.ConvexSplit using (Point; diff)
open import Arithmetic.Halving using (DistribOverSum)
open import Arithmetic.LengthHomogeneity using (Homogeneous)
open import Arithmetic.LengthLaws using (LengthLaws)
open import Arithmetic.OrderedGroup using (OrderedAbelianGroup; Scaling)
open import Data.Product.Base using (∃)
open import Level using () renaming (zero to lzero)
module Arithmetic.WidthPriceAt
  (G : OrderedAbelianGroup lzero lzero) (L : LengthLaws G) (S : Scaling G)
  (D : DistribOverSum G S) (H : Homogeneous G L S)
  (ℓ : Point → OrderedAbelianGroup.Carrier G) (isℓ : ∀ e → LengthLaws.IsLen L e (ℓ e))
  (total : ∀ v → ∃ λ a → LengthLaws.IsLen L v a) where

open import Arithmetic.PathHull using (pair)
import Arithmetic.EdgeCutLists as ECL
import Arithmetic.WListPrice G L S D H ℓ isℓ as WP
import Arithmetic.WidthPriceLaw as WPL
open import Arithmetic.MaskMembers using (members)
open import Data.List.Base using (List)
open import Data.Vec.Base using (lookup)
open import Relation.Binary.PropositionalEquality using (sym)

module _ (AP : WP.AddPoint) (SB : WP.Sub) (W : List Point) where
  private
    lp = WP.wList-ListPrice AP SB
    module E = ECL.Over G L S D H ℓ isℓ total WP.wL lp
    module A = E.At W

  -- The price of a pair of sites is the length of the difference of their positions.
  price-at : ∀ p q → LengthLaws.IsLen L (diff (lookup A.pts q) (lookup A.pts p)) (A.R.δ (pair p q))
  price-at = WPL.price-of (lookup A.pts) G L S D H ℓ isℓ total A.R.δ
    (λ p q → sym (E.wList-indep (lookup A.pts) (members (lookup A.pts) (pair p q))))
