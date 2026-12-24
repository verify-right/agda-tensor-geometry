{-# OPTIONS --safe --without-K #-}
-- The hypothesis list `A10AllFinal6.Hyps⁺⁺` for δL = wL, the width of the hull polygon,
-- modulo `OpenFacts`.
--
-- Eto, The Integers We Thought We Knew, Lemma A.10:
-- https://hexagonmath.org/pdf/2612.04265v1#page=45
--
-- `Hyps⁺⁺-wL : OpenFacts → Hyps⁺⁺`. Proved from `AddPoint` and `Sub`:
--   listPrice     WListPrice.wList-ListPrice
--   P, price-eq   WidthPrice.price-wL (mono-wL, wire-wL)
--   laws1D        A10LawsWL.laws-wL (ListPriceCutSub.cut-sub, WidthFlat.flat-wL)
--   pair-wire     WidthWire.wire-wL (eL = 0)
--   Hy            WidthHyp.hyp-wL: leaf WidthPriceHyps.leaf, edges EdgeCutCrossingEdge.crossing-edge
-- Open (`OpenFacts`, a Σ-type): AddPoint, Sub, `PricesT` (EuclideanPriceLaws W for all W)
-- and `ConverseT` (PriceConverseLaws W for all W).
open import Arithmetic.A10Finite using (RatHull; InSquare; far-set)
open import Arithmetic.PlanarEdgeSeparation using (NonCollinear)
open import Arithmetic.ProjectionChain using (Vec)
open import Data.List.Base using (List; _∷_)
open import Data.Rational.Base as ℚ using (ℚ; 0ℚ) renaming (_<_ to _<ℚ_)

module Arithmetic.A10HypsWL (cx cy ρ : ℚ) (0<ρ : 0ℚ <ℚ ρ) (x : Vec) (xs : List Vec)
  (inbox : InSquare cx cy ρ (x ∷ xs))
  (RS : NonCollinear (x ∷ xs) → RatHull (x ∷ xs))
  (RB : NonCollinear (x ∷ xs) → ∀ ε (0<ε : 0ℚ <ℚ ε) → RatHull (far-set cx cy ρ 0<ρ (x ∷ xs) ε 0<ε)) where

open import Algebra.Structures using (IsCommutativeRing)
open import Arithmetic.A10Collinear using (module Line)
import Arithmetic.A10AllFinal2
import Arithmetic.A10AllFinal5
import Arithmetic.A10AllFinal6
import Arithmetic.A10LawsWL
import Arithmetic.WidthColOff
open import Arithmetic.A10Collinear⁺ using (module Line⁺)
open import Arithmetic.A6toA10 using (module Assemble)
open import Arithmetic.A9Induction using (module Over‴)
open import Arithmetic.EdgeCutCrossingEdge using (crossing-edge)
open import Arithmetic.EdgeCutNodeHyp using (module Node)
open import Arithmetic.Halving using (DistribOverSum)
import Arithmetic.ListPrice as LP
open import Arithmetic.OrderedDomain using (OrderedDomain)
open import Arithmetic.OrderedDomainLength using (Embedding; module Lengths)
open import Arithmetic.RadicalUnion using (Rad; Rad-embedding)
open import Arithmetic.RadicalUnionRoots using (rad-total-length; rad-noinf; rad-hasRoots)
import Arithmetic.WListPrice as WP0
import Arithmetic.WidthPrice as WPr0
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
  module Lp = Line⁺ Rad Rad-embedding cx cy ρ 0<ρ
  module F6 = Arithmetic.A10AllFinal6 cx cy ρ 0<ρ x xs inbox RS RB
  module LW = Arithmetic.A10LawsWL cx cy ρ 0<ρ x xs inbox RS RB
  module WCO = Arithmetic.WidthColOff Rad Rad-embedding rad-noinf rad-hasRoots rad-total-length cx cy ρ 0<ρ x xs
  module WPr = WPr0 Rad Rad-embedding rad-total-length D ℓ isℓ cx cy ρ 0<ρ

OpenFacts : Set
OpenFacts = WCO.OpenFacts

Hyps⁺⁺-wL : OpenFacts → F6.Hyps⁺⁺
Hyps⁺⁺-wL O = record
  { δL = WP.wL
  ; listPrice = WCO.listPrice O
  ; Hy = WCO.hy O
  ; P = LW.P-wL (proj₁ O) (proj₁ (proj₂ O))
  ; price-eq = LW.price-eq-wL (proj₁ O) (proj₁ (proj₂ O))
  ; laws1D = LW.laws-wL (proj₁ O) (proj₁ (proj₂ O))
  ; pair-wire = WCO.wire O
  }
