{-# OPTIONS --safe --without-K #-}
-- The Euclidean price laws of NodeGeomHyp, stated once.
--
-- Eto, The Integers We Thought We Knew, Lemmas A.8 and A.9:
-- https://hexagonmath.org/pdf/2612.04265v1#page=45
--
-- `EuclideanPriceLaws` collects the three fields of `NodeGeomWidth.NodeGeomHyp` that do
-- not depend on a cut:
--   hull-geom      a Hull certificate places the site in the convex hull of the positions;
--   between-geom   Between p z q places z in the segment [p, q];
--   price          the seam price d p q is the length of pts q − pts p.
-- They relate the combinatorial predicates Hull, Between and d of the price δ to Euclidean
-- geometry; the first two are what strict convexity of the norm gives (the ℓ¹ length
-- does not satisfy them in general).
open import Data.Nat.Base using (ℕ)
module Arithmetic.EuclideanPriceLaws {N : ℕ} where

open import Arithmetic.ConvexCalculus using (module Calc)
open import Arithmetic.ConvexSplit using (Point; diff)
open import Arithmetic.ClipWidthCut using () renaming (sites to msites)
open import Arithmetic.Halving using (DistribOverSum)
open import Arithmetic.Intersecting {N} using (module Prices)
open import Arithmetic.LengthHomogeneity using (Homogeneous)
open import Arithmetic.LengthLaws using (LengthLaws)
open import Arithmetic.OrderedGroup using (OrderedAbelianGroup; Scaling)
open import Arithmetic.PointCutNode {N} using (module Geom)
open import Arithmetic.PointCutTree
open import Arithmetic.PointUniverse
open import Arithmetic.WalkTelescope using (QPlane)
open import Arithmetic.Zonogon using (∈L)
import Arithmetic.WidthMask as WM
open import Data.Fin.Base using (Fin)
open import Data.Fin.Subset using (Subset; ⁅_⁆; Nonempty; _⊆_)
open import Data.List.Base using (List; _∷_; [])
open import Data.Product.Base using (∃)
open import Data.Vec.Base using (Vec; lookup)
open import Level using () renaming (zero to lzero)
open import Relation.Binary.PropositionalEquality using (_≡_)

open Calc QPlane using (Conv)

module Over (G : OrderedAbelianGroup lzero lzero) (L : LengthLaws G) (S : Scaling G)
  (D : DistribOverSum G S) (H : Homogeneous G L S)
  (ℓ : Point → OrderedAbelianGroup.Carrier G) (isℓ : ∀ e → LengthLaws.IsLen L e (ℓ e))
  (total : ∀ v → ∃ λ a → LengthLaws.IsLen L v a)
  (let open OrderedAbelianGroup G renaming (Carrier to V))
  (δ : Subset N → V)
  (sub : Prices.Intersecting commutativeMonoid _≤_ ≤-reflexive ≤-trans +-mono-≤ δ)
  (point : ∀ p → δ ⁅ p ⁆ ≡ 0#)
  (grows : ∀ {A B} → Nonempty A → A ⊆ B → δ A ≤ δ B)
  (cancel : Prices.Cancel commutativeMonoid _≤_ ≤-reflexive ≤-trans +-mono-≤ δ)
  (pts : Vec Point N) where

  private
    P : Fin N → Point
    P = lookup pts
    module W = WM P
    w : Subset N → V
    w = W.wMask G L S D H ℓ isℓ
  open Geom G δ sub point grows cancel w
  open T.O.St using (Hull; Between; d)

  record EuclideanPriceLaws : Set where
    field
      hull-geom : ∀ {Z′ z} → Hull Z′ z → Conv (msites P Z′) (P z)
      between-geom : ∀ {p z q} → Between p z q → Conv (∈L (P p ∷ P q ∷ [])) (P z)
      price : ∀ {p q} → LengthLaws.IsLen L (diff (P q) (P p)) (d p q)
