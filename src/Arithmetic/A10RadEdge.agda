{-# OPTIONS --safe --without-K #-}
-- Non-collinear A.10 in Rad from the edge-cut trace.
--
-- Eto, The Integers We Thought We Knew, Lemma A.10:
-- https://hexagonmath.org/pdf/2612.04265v1#page=45
--
-- `ExcessCompare` in Rad,  W_S + δ S′ ≤ W_S′ + δ S  (S′ = S ∪ {L, R}),
-- is the output of Arithmetic.EdgeCutLists.Over.a10-edge′, e S ≤ e S′ with
-- e = wL − δL, once the width wL of the hull polygon is identified with the half
-- perimeter measured in Rad:
--   wL-measured   wL (x ∷ ys) ≡ Measured.W (measured-rad R) for every RatHull R of x ∷ ys
--                 (Arithmetic.PolygonHullWidth.per-hull).
-- The lemma holds in Rad with the scaling t ⊙ a = ι t · a.
--
-- Hypotheses of `a10-rad-edge`, besides the square and a non-collinear x ∷ xs:
--   δL, ListPrice   a price on lists with the laws of Arithmetic.ListPrice;
--   Hyp             Arithmetic.EdgeCutLists.Over.Hyp (A9 and geom);
--   mono-empty      δL [] ≤ δL Z (monotonicity at the empty list; `grows` needs a member);
--   wire            δL {L, R} = ι(2t).
module Arithmetic.A10RadEdge where

open import Arithmetic.A10Final using (measured-tower)
open import Arithmetic.A10Finite using (RatHull; Measured; InSquare; far-set; poly; start; sites; covers)
open import Arithmetic.A10Trace using (farT⁺; farT⁺->)
open import Arithmetic.A10Union using (measured-rad; module A10Rad)
open import Arithmetic.ConvexCalculus using (module Calc)
open import Arithmetic.EdgeCutGeometry using (hull-sub)
open import Arithmetic.EdgeCutLists using (module Over)
open import Arithmetic.FarPointHexagon using (L; R)
open import Arithmetic.FiniteLengthTower using (finite-tower)
open import Arithmetic.Halving using (DistribOverSum)
open import Arithmetic.HullPolygon using (HullRep; hullPolygon)
import Arithmetic.ListPrice as LP
open import Arithmetic.NoInfinitesimals using (half)
open import Arithmetic.OrderedDomain using (OrderedDomain; module Lemmas)
open import Arithmetic.OrderedDomainLength using (Embedding; module Lengths)
open import Arithmetic.PlanarEdgeSeparation using (NonCollinear)
open import Arithmetic.PolygonHullWidth using (per-hull; HullIncl)
open import Arithmetic.PolygonWidth using (perF-Per; perF)
open import Arithmetic.ProjectionChain using (Vec; edges)
open import Arithmetic.RadicalUnion using (Rad; Rad-embedding)
open import Arithmetic.RadicalUnionRoots using (rad-total-length)
open import Arithmetic.RatHullOf using (ratHull; nc-mono)
open import Arithmetic.WalkTelescope using (QPlane)
open import Algebra.Structures using (IsCommutativeRing)
open import Data.List.Base using (List; _∷_; _++_; [])
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Membership.Propositional.Properties using (∈-++⁺ˡ)
open import Data.List.Relation.Unary.Any using (here)
open import Data.Product.Base using (_,_; proj₁; proj₂)
open import Data.Rational.Base as ℚ using (ℚ; 0ℚ; ½) renaming (_<_ to _<ℚ_; _+_ to _+ℚ_)
import Data.Rational.Properties as Q
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong)

open Calc QPlane using (conv-mono; conv-idem)

private
  module RD = OrderedDomain Rad
  module RL = Lemmas Rad
  module Len = Lengths Rad Rad-embedding
  open Embedding Rad-embedding using (ι)
  G = Len.group
  Lg = Len.lengths
  Sc = Len.scaling

  D : DistribOverSum G Sc
  D a x y = IsCommutativeRing.distribˡ RD.isCommutativeRing (ι a) x y

  ℓ : Vec → RD.Carrier
  ℓ e = proj₁ (rad-total-length e)

  isℓ : ∀ e → Len.IsLenK e (ℓ e)
  isℓ e = proj₂ (rad-total-length e)

module _ (δL : List Vec → RD.Carrier) (P : LP.ListPrice G δL) where
  private module O = Over G Lg Sc D Len.homogeneous ℓ isℓ rad-total-length δL P

  -- The width of the hull polygon is the half perimeter measured in Rad.
  wL-measured : ∀ {x ys} (Rh : RatHull (x ∷ ys)) → O.wL (x ∷ ys) ≡ Measured.W (measured-rad Rh)
  wL-measured {x} {ys} Rh = trans (cong (λ a → ι ½ RD.* a) per-eq)
    (cong (λ c → ι c RD.* Measured.pp (measured-rad Rh)) (sym (Q.*-identityʳ ½)))
    where
    hp = hullPolygon x ys
    PQ : HullIncl (HullRep.poly hp) (HullRep.base hp) (poly Rh) (start Rh)
    PQ c = conv-idem (conv-mono (λ m → covers Rh m) (HullRep.from hp c))
    QP : HullIncl (poly Rh) (start Rh) (HullRep.poly hp) (HullRep.base hp)
    QP c = HullRep.to hp (conv-mono (λ m → sites Rh m) c)
    per-eq : perF G Lg Sc D ℓ isℓ (edges (HullRep.poly hp)) ≡ Measured.pp (measured-rad Rh)
    per-eq = per-hull {HullRep.poly hp} {HullRep.base hp} {poly Rh} {start Rh} PQ QP G Lg Sc Len.homogeneous (perF-Per G Lg Sc D ℓ isℓ (edges (HullRep.poly hp))) (Measured.per (measured-rad Rh))
