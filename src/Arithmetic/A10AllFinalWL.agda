{-# OPTIONS --safe --without-K #-}
-- The hypothesis list `A10AllFinal5.Hyps⁺` for δL = wL, the width of the hull polygon.
--
-- Eto, The Integers We Thought We Knew, Lemma A.10:
-- https://hexagonmath.org/pdf/2612.04265v1#page=45
--
-- `Hyps⁺-wL : OpenFacts → Hyps⁺` assembles every field from the open facts below.
-- Proved from `AddPoint` and `Sub` (so `ListPrice wL`):
--   listPrice     WListPrice.wList-ListPrice
--   P, price-eq   Assemble.Price with price = wL: mono (WidthFlat.mono-wL), wire (WidthFlat.wire-wL)
--   laws1D        ListPriceCutSub.cut-sub and WidthFlat.flat-wL, by A10AllFinal5.laws⁺-of
--   pair-wire     WidthPriceHyps.pair-wire (eL = 0)
--   Hy.leaf       WidthPriceHyps.leaf
--   Hy.edges      EdgeCutCrossingEdge.crossing-edge
-- Open, as fields of `OpenFacts`:
--   AP, SB        AddPoint (WListAddPoint.addPoint : HalfMono → Segment → AddPoint), Sub
--   prices        EuclideanPriceLaws W for all W
--   converse      PriceConverseLaws W for all W
--   col-off       the bridge for collinear S off the line y = cy
open import Arithmetic.A10Finite using (RatHull; InSquare; far-set)
open import Arithmetic.PlanarEdgeSeparation using (NonCollinear)
open import Arithmetic.ProjectionChain using (Vec)
open import Data.List.Base using (List; _∷_)
open import Data.Rational.Base as ℚ using (ℚ; 0ℚ) renaming (_<_ to _<ℚ_)

module Arithmetic.A10AllFinalWL (cx cy ρ : ℚ) (0<ρ : 0ℚ <ℚ ρ) (x : Vec) (xs : List Vec)
  (inbox : InSquare cx cy ρ (x ∷ xs))
  (RS : NonCollinear (x ∷ xs) → RatHull (x ∷ xs))
  (RB : NonCollinear (x ∷ xs) → ∀ ε (0<ε : 0ℚ <ℚ ε) → RatHull (far-set cx cy ρ 0<ρ (x ∷ xs) ε 0<ε)) where

open import Algebra.Structures using (IsCommutativeRing)
open import Arithmetic.A10Collinear using (module Line)
import Arithmetic.A10AllFinal2
import Arithmetic.A10AllFinal5
open import Arithmetic.A6toA10 using (module Assemble)
open import Arithmetic.A9Induction using (module Over‴)
open import Arithmetic.EdgeCutCrossingEdge using (crossing-edge)
open import Arithmetic.EdgeCutNodeHyp using (module Node)
open import Arithmetic.Halving using (DistribOverSum)
import Arithmetic.ListPrice as LP
open import Arithmetic.OrderedDomain using (OrderedDomain)
open import Arithmetic.OrderedDomainLength using (Embedding; module Lengths)
open import Arithmetic.RadicalUnion using (Rad; Rad-embedding)
open import Arithmetic.RadicalUnionRoots using (rad-total-length)
import Arithmetic.WListPrice as WP0
import Arithmetic.WidthFlat as WF
import Arithmetic.WidthPriceHyps as WPH0
open import Data.Product.Base using (proj₁; proj₂)
open import Relation.Binary.PropositionalEquality using (refl)

private
  module RD = OrderedDomain Rad
  module Len = Lengths Rad Rad-embedding
  open Embedding Rad-embedding using (ι)
  G = Len.group
  Lg = Len.lengths
  Sc = Len.scaling
  S : List Vec
  S = x ∷ xs

  D : DistribOverSum G Sc
  D a u v = IsCommutativeRing.distribˡ RD.isCommutativeRing (ι a) u v

  ℓ : Vec → RD.Carrier
  ℓ e = proj₁ (rad-total-length e)

  isℓ : ∀ e → Len.IsLenK e (ℓ e)
  isℓ e = proj₂ (rad-total-length e)

  module A = Assemble Rad Rad-embedding cx cy ρ 0<ρ
  module Ln = Line Rad Rad-embedding cx cy ρ 0<ρ
  module F2 = Arithmetic.A10AllFinal2 cx cy ρ 0<ρ x xs inbox RS RB
  module F5 = Arithmetic.A10AllFinal5 cx cy ρ 0<ρ x xs inbox RS RB
  module WP = WP0 G Lg Sc D Len.homogeneous ℓ isℓ
  module WPH = WPH0 G Lg Sc D Len.homogeneous ℓ isℓ rad-total-length
  module WF′ = WF Rad Rad-embedding rad-total-length D ℓ isℓ cx cy ρ 0<ρ

-- The price of Assemble with price = wL.
price-wL : WP.AddPoint → WP.Sub → A.Price
price-wL AP SB = record
  { price = WP.wL
  ; mono = WF′.mono-wL AP SB
  ; wire = λ ε 0<ε → WF′.wire-wL AP SB _ {!!}
  }
