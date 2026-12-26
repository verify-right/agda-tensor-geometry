{-# OPTIONS --safe --without-K #-}
-- Lemma A.10 in Rad with all remaining hypotheses in one record.
--
-- Eto, The Integers We Thought We Knew, Lemma A.10:
-- https://hexagonmath.org/pdf/2612.04265v1#page=45
--
-- Assembles Arithmetic.A10RadFinal.a10-rad (Rad-carrier hypotheses discharged), the
-- non-collinear comparison Arithmetic.A10RadEdge (Edge.a10-edge-total data),
-- the collinear case on the line y = cy (Arithmetic.A10Collinear⁺.colData-of) and
-- the collinear case off the line (Arithmetic.A10FlatOffline.a10-flat).
--
-- Fields of `Hyps`:
--   (i)   the price: δL with `ListPrice`, an `Assemble.Price` P agreeing with δL
--         (`price-eq`), and the 1-D laws `PriceLaws1D` of P;
--   (ii)  geometric facts: `Over.Hyp` (A9 and geom), `PairWire`;
--   (iii) bridge `col-off`: for collinear S off the line y = cy, the comparison
--         e S ≤ e S′ (S′ = S ∪ {L, R}, from `a10-flat`) yields `ColData`.
-- `mono-empty` is not a field: it follows from P.mono and `price-eq`.
open import Arithmetic.A10Collinear using (module Line)
open import Arithmetic.A10Collinear⁺ using (module Line⁺)
open import Arithmetic.A10Finite using (RatHull; Measured; InSquare; far-set)
open import Arithmetic.A10Limit using (module Unique)
open import Arithmetic.Halving using (DistribOverSum)
open import Algebra.Structures using (IsCommutativeRing)
open import Arithmetic.A10RadEdge using (measured-total)
import Arithmetic.A10RadEdge as RE
open import Arithmetic.A10RadFinal using (a10-rad; H-rad)
open import Arithmetic.A10Final using (measured-tower)
open import Arithmetic.A10Union using (measured-rad)
open import Arithmetic.A6toA10 using (module Assemble; module Final)
open import Arithmetic.EdgeCutGeometry using (hull-sub)
open import Arithmetic.PlanarHull using (InHull)
open import Arithmetic.EdgeCutLists using (module Over)
import Arithmetic.A10FlatOffline as Flat
import Arithmetic.ListPrice as LP
open import Arithmetic.OrderedDomain using (OrderedDomain)
open import Arithmetic.OrderedDomainLength using (Embedding; module Lengths)
open import Arithmetic.PlanarEdgeSeparation using (NonCollinear)
open import Arithmetic.PlanarHullCollinear using (¬nc⇒collinear)
open import Arithmetic.ProjectionChain using (Vec)
open import Arithmetic.RadicalUnion using (Rad; Rad-embedding)
open import Arithmetic.RadicalUnionRoots using (rad-hasRoots; rad-noinf; rad-total-length)
open import Data.List.Base using (List; _∷_; [])
open import Data.List.Membership.Propositional.Properties using (∈-++⁺ˡ)
open import Data.List.Relation.Unary.Any using (here)
import Data.List.Relation.Unary.All as All
open import Data.Product.Base using (proj₁; proj₂)
open import Data.Rational.Base as ℚ using (ℚ; 0ℚ) renaming (_<_ to _<ℚ_)
import Data.Rational.Properties as Q
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong₂; subst₂)
open import Relation.Nullary using (¬_; Dec; yes; no)
open import Relation.Nullary.Decidable using (¬?)
open import Function.Base using (_∘_)

module Arithmetic.A10All (cx cy ρ : ℚ) (0<ρ : 0ℚ <ℚ ρ) (x : Vec) (xs : List Vec)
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

module OS δL lp = Over G Lg Sc D Len.homogeneous ℓ isℓ rad-total-length δL lp

-- Opaque, so that the checker does not normalise the field types of `Hyps`.
opaque
  PairWireT : ∀ δL → LP.ListPrice G δL → Set
  FlatCmpT : ∀ δL → LP.ListPrice G δL → Set
  FlatCmpT δL lp = ∀ ε (0<ε : 0ℚ <ℚ ε) → RD._≤_ (OS.eL δL lp S) (OS.eL δL lp (far-set cx cy ρ 0<ρ S ε 0<ε))

  PairWireT δL lp = Flat.Flat.PairWire G Lg Sc D Len.homogeneous ℓ isℓ rad-total-length δL lp

record Hyps : Set₁ where
  field
    δL : List Vec → RD.Carrier
    listPrice : LP.ListPrice G δL

  private module O = Over G Lg Sc D Len.homogeneous ℓ isℓ rad-total-length δL listPrice

  field
    -- geometric facts: A9 and the cut geometry (EdgeCutLists.Over.Hyp)
    Hy : O.Hyp
    -- the price of Assemble (monotone, wire law) is the list price δL
    P : A.Price
    price-eq : ∀ Z → A.Price.price P Z ≡ δL Z
    -- Lemmas A.8 and A.9 in one dimension, for sets on the line y = cy
    laws1D : Ln.PriceLaws1D P
    -- the price of two points is at least their distance (Theorem A.1(d))
    pair-wire : PairWireT δL listPrice
    -- bridge: for collinear S off the line y = cy, the comparison e S ≤ e S′ for all ε
    -- (the conclusion of a10-flat) gives the ColData of Assemble
    col-off : FlatCmpT δL listPrice → ¬ NonCollinear S → ¬ Ln.OnLine S → A.Col.ColData P S

module _ (H : Hyps) where
  open Hyps H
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
    (RE.Edge.compare′ δL listPrice cx cy ρ 0<ρ x xs nc inbox Hy (RS nc) (RB nc) mono-empty wire′ ε 0<ε)

  -- collinear S: on the line y = cy by `colData-of`, off it through `a10-flat` and `col-off`
  opaque
    unfolding FlatCmpT PairWireT
    flat-cmp : ¬ NonCollinear S → FlatCmpT δL listPrice
    flat-cmp ¬nc ε 0<ε = Flat.Flat.a10-flat G Lg Sc D Len.homogeneous ℓ isℓ rad-total-length δL listPrice
      Hy pair-wire {S} {far-set cx cy ρ 0<ρ S ε 0<ε} {x} (¬nc⇒collinear ¬nc) (here refl) sub
      where
      sub : ∀ {y} → InHull S y → InHull (far-set cx cy ρ 0<ρ S ε 0<ε) y
      sub = hull-sub {S} {far-set cx cy ρ 0<ρ S ε 0<ε} (λ m → ∈-++⁺ˡ m)

  col-case : ¬ NonCollinear S → A.Col.ColData P S
  col-case ¬nc with online? S
  ... | yes onl = Lp.For⁺.colData-of x xs inbox onl P laws1D
  ... | no off = col-off (flat-cmp ¬nc) ¬nc off

  -- Lemma A.10 in Rad: W_S ≤ price S.
  a10-all : RD._≤_ (Final.width Rad Rad-embedding cx cy ρ 0<ρ x xs inbox RS RB (H-rad cx cy ρ 0<ρ x xs inbox RS RB P cmp col-case)) (A.Price.price P S)
  a10-all = a10-rad cx cy ρ 0<ρ x xs inbox RS RB P cmp col-case
