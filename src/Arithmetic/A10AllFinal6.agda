{-# OPTIONS --safe --without-K #-}
-- Lemma A.10 in Rad: `A10AllFinal4` (derived `col-off`) with the repaired 1-D laws of `A10AllFinal5`.
--
-- Final hypotheses of `a10-all⁺⁺` (fields of `Hyps⁺⁺`, no `col-off`, no `mono-empty`):
--   δL, listPrice  list price and its laws;  Hy  leaf, Euclidean price, converse and crossing-edge laws;
--   P, price-eq    Assemble.Price (mono, wire) equal to δL;
--   laws1D         `Line⁺.PriceLaws1D⁺ P`: cut-sub for cuts with a common point, and flat≤;
--   pair-wire      eL {p, q} ≤ 0.
-- `OpenForSatisfiability` lists the fields not yet known to be satisfiable.
--
-- Eto, The Integers We Thought We Knew, Lemma A.10:
-- https://hexagonmath.org/pdf/2612.04265v1#page=45
--
-- `A10All.Hyps.Hy : Over.Hyp` (A9 and geom) is replaced by `Hyp‴`: the leaf law `triple`, the Euclidean
-- price laws `prices`, the converse laws `converse` and the crossing edges `edges`. Lemma A.9 is derived
-- (`Over‴.A9-all`) and the non-collinear comparison e S ≤ e S′ is `Over‴.a10-edge‴`; both enter through
-- `A10EdgeTotal.compare‴`, generic in the ordered domain, because the same steps with concrete Rad
-- arguments exhaust the heap.
--
-- Fields of `Hyps⁺⁺`:
--   δL, listPrice   the price on lists and its laws (`ListPrice`);
--   Hy              `Hyp‴`;
--   P, price-eq     an `Assemble.Price` P agreeing with δL;
--   laws1D          `PriceLaws1D` of P (collinear S on the line y = cy);
--   pair-wire       the price law e{p, q} ≤ 0 (`A10FlatOffline.PairWire`); with `Hy` it gives
--                   e S ≤ e S′ for collinear S, S′ = S ∪ {L, R} (`A10FlatGen.flat-gen`);
-- `col-off` is derived: for collinear S off the line y = cy, `A10ColOffData.colData-off` builds
-- `ColData` from the comparison e S ≤ e S′ and the hexagon bound `ColOffHexProof.hex-off`.
-- `mono-empty` is not a field: it follows from P.mono and `price-eq`.
import Arithmetic.A10FlatGen as FlatGen
open import Arithmetic.A10FlatOffline using (module Flat)
open import Arithmetic.A10Collinear using (module Line)
open import Arithmetic.A10Collinear⁺ using (module Line⁺)
import Arithmetic.A10ColOffData as ColOff
open import Arithmetic.A10Finite using (RatHull; Measured; InSquare; far-set)
open import Arithmetic.A10Limit using (module Unique)
open import Arithmetic.A10Trace using (farT⁺)
open import Relation.Binary.Construct.Closure.ReflexiveTransitive using (_◅_) renaming (ε to nil)
open import Arithmetic.Halving using (DistribOverSum)
open import Algebra.Structures using (IsCommutativeRing)
open import Arithmetic.A10RadEdge using (measured-total)
import Arithmetic.A10RadEdge as RE
open import Arithmetic.ConvexCalculus using (module Calc)
open import Arithmetic.HullPolygon using (HullRep; hullPolygon)
open import Arithmetic.PolygonHullWidth using (per-hull; HullIncl)
open import Arithmetic.PolygonWidth using (perF-Per; perF)
open import Arithmetic.WalkTelescope using (QPlane)
open import Arithmetic.A10Finite using (poly; start; sites; covers)
open import Arithmetic.ProjectionChain using (edges)
open import Arithmetic.A10RadFinal using (a10-rad; H-rad)
open import Arithmetic.A10Final using (measured-tower)
open import Arithmetic.A10Union using (measured-rad)
open import Arithmetic.A6toA10 using (module Assemble; module Final)
open import Arithmetic.EdgeCutGeometry using (hull-sub)
open import Arithmetic.PlanarHull using (InHull)
open import Arithmetic.EdgeCutLists using (module Over)
open import Arithmetic.A9Induction using (module Over‴)
import Arithmetic.ListPrice as LP
open import Arithmetic.OrderedDomain using (OrderedDomain; module Lemmas)
open import Arithmetic.OrderedGroup using (OrderedAbelianGroup)
open import Arithmetic.OrderedDomainLength using (Embedding; module Lengths)
open import Arithmetic.PlanarEdgeSeparation using (NonCollinear)
open import Arithmetic.PlanarHullCollinear using (¬nc⇒collinear; Collinear)
open import Arithmetic.ProjectionChain using (Vec)
open import Arithmetic.RadicalUnion using (Rad; Rad-embedding)
open import Arithmetic.RadicalUnionRoots using (rad-hasRoots; rad-noinf; rad-total-length)
open import Data.List.Base using (List; _∷_; [])
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Membership.Propositional.Properties using (∈-++⁺ˡ)
open import Data.List.Relation.Unary.Any using (here)
import Data.List.Relation.Unary.All as All
open import Data.Product.Base using (proj₁; proj₂; _,_)
open import Data.Rational.Base as ℚ using (ℚ; 0ℚ; ½) renaming (_<_ to _<ℚ_)
import Data.Rational.Properties as Q
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong₂; subst₂)
open import Relation.Nullary using (¬_; Dec; yes; no)
open import Relation.Binary.PropositionalEquality using (cong)
open import Relation.Nullary.Decidable using (¬?)
open import Function.Base using (_∘_)

module Arithmetic.A10AllFinal6 (cx cy ρ : ℚ) (0<ρ : 0ℚ <ℚ ρ) (x : Vec) (xs : List Vec)
  (inbox : InSquare cx cy ρ (x ∷ xs))
  (RS : NonCollinear (x ∷ xs) → RatHull (x ∷ xs))
  (RB : NonCollinear (x ∷ xs) → ∀ ε (0<ε : 0ℚ <ℚ ε) → RatHull (far-set cx cy ρ 0<ρ (x ∷ xs) ε 0<ε)) where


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
  module Lp = Line⁺ Rad Rad-embedding cx cy ρ 0<ρ

  online? : ∀ Z → Dec (Ln.OnLine Z)
  online? Z with All.all? (λ z → proj₂ z Q.≟ cy) Z
  ... | yes a = yes (λ m → All.lookup a m)
  ... | no ¬a = no (λ h → ¬a (All.tabulate h))

private module CO = ColOff Rad Rad-embedding rad-noinf rad-hasRoots rad-total-length cx cy ρ 0<ρ x xs

module OS δL lp = Over G Lg Sc D Len.homogeneous ℓ isℓ rad-total-length δL lp

record Hyps⁺⁺ : Set₁ where
  field
    δL : List Vec → RD.Carrier
    listPrice : LP.ListPrice G δL

  field
    -- leaf law, Euclidean price laws, converse laws and crossing edges (A9Induction.Hyp‴)
    Hy : CO.HypU δL listPrice
    -- the price of Assemble (monotone, wire law) is the list price δL
    P : A.Price
    price-eq : ∀ Z → A.Price.price P Z ≡ δL Z
    -- Lemmas A.8 and A.9 in one dimension, for sets on the line y = cy
    laws1D : Lp.PriceLaws1D⁺ P
    -- eL {p, q} ≤ 0; with Hy it gives e S ≤ e S′ for collinear S (A10FlatGen.flat-gen)
    pair-wire : CO.WireU δL listPrice

module _ (H : Hyps⁺⁺) where
  open Hyps⁺⁺ H
  private module O = Over G Lg Sc D Len.homogeneous ℓ isℓ rad-total-length δL listPrice

  private
    mono-empty : ∀ Z → RD._≤_ (δL []) (δL Z)
    mono-empty Z = subst₂ RD._≤_ (price-eq []) (price-eq Z) (A.Price.mono P {[]} {Z} (λ ()))

    wire′ : ∀ ε (0<ε : 0ℚ <ℚ ε) → _
    wire′ ε 0<ε = trans (sym (price-eq _)) (A.Price.wire P ε 0<ε)

  -- the comparison of excesses for non-collinear S, in the measured hulls of `measured-rad`
  cmp : (nc : NonCollinear S) → ∀ ε (0<ε : 0ℚ <ℚ ε) →
    RD._≤_ (RD._+_ (Measured.W (measured-rad (RS nc))) (A.Price.price P (far-set cx cy ρ 0<ρ S ε 0<ε)))
           (RD._+_ (Measured.W (measured-rad (RB nc ε 0<ε))) (A.Price.price P S))
  cmp nc ε 0<ε = subst₂ RD._≤_
    (cong₂ RD._+_ (sym (Unique.W-unique Rad Rad-embedding (measured-rad (RS nc)) (measured-total (RS nc)))) (sym (price-eq _)))
    (cong₂ RD._+_ (sym (Unique.W-unique Rad Rad-embedding (measured-rad (RB nc ε 0<ε)) (measured-total (RB nc ε 0<ε)))) (sym (price-eq _)))
    (RE.compare‴ δL listPrice (CO.hyp-use Hy) {x} {xs} {x} nc (λ m → ∈-++⁺ˡ m) (RS nc) (RB nc ε 0<ε))

  flat-cmp-of : ¬ NonCollinear S → CO.FlatCmpU δL listPrice
  flat-cmp-of ¬nc = CO.flat-cmp-gen δL listPrice Hy pair-wire ¬nc

  -- off the line y = cy: the off-line witness is the negation of `OnLine`
  col-off-of : ¬ NonCollinear S → ¬ Ln.OnLine S → A.Col.ColData P S
  col-off-of ¬nc off = CO.colData-off inbox off δL listPrice P price-eq (flat-cmp-of ¬nc) (CO.hex-off-wrap inbox off δL listPrice)

  -- collinear S: on the line y = cy by `colData-of`, off it through `a10-flat` and `col-off`
  col-case-of : ¬ NonCollinear S → Dec (Ln.OnLine S) → A.Col.ColData P S
  col-case-of ¬nc (yes onl) = Lp.For⁺.colData-of⁺ x xs inbox onl P laws1D
  col-case-of ¬nc (no off) = col-off-of ¬nc off

  col-case : ¬ NonCollinear S → A.Col.ColData P S
  col-case ¬nc = col-case-of ¬nc (online? S)

  -- Lemma A.10 in Rad: W_S ≤ price S.
  a10-all⁺⁺ : RD._≤_ (Final.width Rad Rad-embedding cx cy ρ 0<ρ x xs inbox RS RB (H-rad cx cy ρ 0<ρ x xs inbox RS RB P cmp col-case)) (A.Price.price P S)
  a10-all⁺⁺ = a10-rad cx cy ρ 0<ρ x xs inbox RS RB P cmp col-case

-- Fields whose satisfiability is not established: `Lp.PriceLaws1D⁺.flat≤` (flat bound of Lemma A.9),
-- the AddPoint / Sub laws inside `Hy` and `pair-wire`, and strict convexity (between-geom) in `Hy`.
-- This record only names them; it is not a hypothesis of `a10-all⁺⁺`.
record OpenForSatisfiability (H : Hyps⁺⁺) : Set₁ where
  open Hyps⁺⁺ H
  field
    flat≤-sat : ∀ {Z} → Ln.OnLine Z → RD._≤_ (A.Price.price P Z) (Ln.w Z)
    addpoint-sub-sat : CO.HypU δL listPrice
    between-geom-sat : CO.WireU δL listPrice
