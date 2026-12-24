{-# OPTIONS --safe --without-K #-}
-- Field `between-conv` of PriceConverseLaws for the width wL: a site that is a convex
-- combination of two sites lies between them, because lengths are additive along a segment.
open import Arithmetic.ConvexSplit using (Point; diff)
open import Arithmetic.Halving using (DistribOverSum)
open import Arithmetic.LengthHomogeneity using (Homogeneous; split-additive)
open import Arithmetic.LengthLaws using (LengthLaws)
open import Arithmetic.OrderedGroup using (OrderedAbelianGroup; Scaling)
open import Data.Product.Base using (∃)
open import Level using () renaming (zero to lzero)
module Arithmetic.WidthConverseAt
  (G : OrderedAbelianGroup lzero lzero) (L : LengthLaws G) (S : Scaling G)
  (D : DistribOverSum G S) (H : Homogeneous G L S)
  (ℓ : Point → OrderedAbelianGroup.Carrier G) (isℓ : ∀ e → LengthLaws.IsLen L e (ℓ e))
  (total : ∀ v → ∃ λ a → LengthLaws.IsLen L v a) where

open import Arithmetic.ConvexCalculus using (module Calc)
open import Arithmetic.TwoPointConv using (twoPoint)
open import Arithmetic.WalkTelescope using (QPlane)
open import Arithmetic.Zonogon using (∈L)
open import Arithmetic.ConvexSplit using (scale)
open import Data.List.Base using (List; []; _∷_)
open import Data.Product.Base using (_,_; _×_)
open import Data.Rational.Base using (ℚ; 0ℚ; 1ℚ)
import Data.Rational.Base as R
open import Relation.Binary.PropositionalEquality using (_≡_; sym; subst)
open import Data.Vec.Base using (lookup)
import Arithmetic.WidthPriceAt G L S D H ℓ isℓ total as WPA
import Arithmetic.WListPrice G L S D H ℓ isℓ as WP
import Arithmetic.EdgeCutLists as ECL
open import Arithmetic.PathHull using (pair)
open Calc QPlane using (Conv)
open OrderedAbelianGroup G using (_+_; ≤-reflexive)

-- Length additivity along a segment, for abstract points and lengths.
split-conv : ∀ (a b z : Point) {dab daz dzb} →
  Conv (∈L (a ∷ b ∷ [])) z →
  LengthLaws.IsLen L (diff b a) dab → LengthLaws.IsLen L (diff z a) daz →
  LengthLaws.IsLen L (diff b z) dzb → dab ≡ daz + dzb
split-conv (ax , ay) (bx , by) z cv lab laz lzb with twoPoint ax ay bx by cv
... | t , 0≤t , t≤1 , e1 , e2 =
  split-additive G L S H 0≤t t≤1 lab
    (subst (λ v → LengthLaws.IsLen L v _) e1 laz)
    (subst (λ v → LengthLaws.IsLen L v _) e2 lzb)

module _ (AP : WP.AddPoint) (SB : WP.Sub) (W : List Point) where
  private
    lp = WP.wList-ListPrice AP SB
    module E = ECL.Over G L S D H ℓ isℓ total WP.wL lp
    module A = E.At W

  between-conv-at : ∀ {i z j} → Conv (∈L (lookup A.pts i ∷ lookup A.pts j ∷ [])) (lookup A.pts z) →
    A.Gm.T.O.St.Between i z j
  between-conv-at {i} {z} {j} cv =
    ≤-reflexive (sym (split-conv (lookup A.pts i) (lookup A.pts j) (lookup A.pts z) cv
      (WPA.price-at AP SB W i j) (WPA.price-at AP SB W i z) (WPA.price-at AP SB W z j)))
