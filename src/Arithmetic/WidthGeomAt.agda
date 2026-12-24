{-# OPTIONS --safe --without-K #-}
-- Fields `between-geom` and `hull-geom` of EuclideanPriceLaws for the width wL.
--
-- `StrictSegments` states that equality in the triangle inequality for the length places a point on the
-- segment: if |z - p| + |q - z| <= |q - p| then z = p + t (q - p) for some t in [0, 1].
-- Given it, `Between p z q` puts the position of z in the segment [p, q], and a Hull certificate
-- (a binary tree of such steps) puts it in the convex hull of the positions of the mask.
open import Arithmetic.ConvexSplit using (Point; diff)
open import Arithmetic.Halving using (DistribOverSum)
open import Arithmetic.LengthHomogeneity using (Homogeneous)
open import Arithmetic.LengthLaws using (LengthLaws)
open import Arithmetic.OrderedGroup using (OrderedAbelianGroup; Scaling)
open import Data.Product.Base using (∃)
open import Level using () renaming (zero to lzero)
module Arithmetic.WidthGeomAt
  (G : OrderedAbelianGroup lzero lzero) (L : LengthLaws G) (S : Scaling G)
  (D : DistribOverSum G S) (H : Homogeneous G L S)
  (ℓ : Point → OrderedAbelianGroup.Carrier G) (isℓ : ∀ e → LengthLaws.IsLen L e (ℓ e))
  (total : ∀ v → ∃ λ a → LengthLaws.IsLen L v a) where

open import Arithmetic.ConvexCalculus using (module Calc)
open import Arithmetic.ClipWidthCut using () renaming (sites to msites)
open import Arithmetic.Segment using (Seg)
open import Arithmetic.SegmentConv using (seg-conv)
open import Arithmetic.WalkTelescope using (QPlane)
open import Arithmetic.Zonogon using (∈L)
open import Data.List.Base using (List; _∷_; [])
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Product.Base using (_,_)
open import Data.Vec.Base using (lookup)
open import Relation.Binary.PropositionalEquality using (refl)
import Arithmetic.WListPrice G L S D H ℓ isℓ as WP
import Arithmetic.WidthPriceAt G L S D H ℓ isℓ total as WPA
import Arithmetic.EdgeCutLists as ECL
open Calc QPlane using (Conv; gen; conv-mono; conv-idem)
open OrderedAbelianGroup G using (_+_; _≤_)

-- Equality in the triangle inequality puts z on the segment [p, q].
record StrictSegments : Set where
  field
    strict : ∀ {p z q a b c} → LengthLaws.IsLen L (diff z p) a → LengthLaws.IsLen L (diff q z) b →
      LengthLaws.IsLen L (diff q p) c → a + b ≤ c → Seg p q z

module _ (SS : StrictSegments) (AP : WP.AddPoint) (SB : WP.Sub) (W : List Point) where
  private
    lp = WP.wList-ListPrice AP SB
    module E = ECL.Over G L S D H ℓ isℓ total WP.wL lp
    module A = E.At W
    open StrictSegments SS
  open A.Gm.T.O.St using (Hull; Between)
  module HC = A.Gm.T.O.St.Hull

  between-geom-at : ∀ {p z q} → Between p z q →
    Conv (∈L (lookup A.pts p ∷ lookup A.pts q ∷ [])) (lookup A.pts z)
  between-geom-at {p} {z} {q} b = seg-conv (strict {lookup A.pts p} {lookup A.pts z} {lookup A.pts q}
    (WPA.price-at AP SB W p z) (WPA.price-at AP SB W z q) (WPA.price-at AP SB W p q) b)

  hull-geom-at : ∀ {Z′ z} → Hull Z′ z → Conv (msites (lookup A.pts) Z′) (lookup A.pts z)
  hull-geom-at (HC.given {p} p∈) = gen (p , p∈ , refl)
  hull-geom-at (HC.segment {p} {z} {q} hp hq b) =
    conv-idem (conv-mono pick (between-geom-at b))
    where
    pick : ∀ {m} → ∈L (lookup A.pts p ∷ lookup A.pts q ∷ []) m → Conv (msites (lookup A.pts) _) m
    pick (here refl) = hull-geom-at hp
    pick (there (here refl)) = hull-geom-at hq
