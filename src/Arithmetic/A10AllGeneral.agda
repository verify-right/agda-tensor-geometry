{-# OPTIONS --safe --without-K #-}
-- The two cases of Lemma A.10 over an ordered domain M, from laws of a price on lists of points.
--
-- Eto, The Integers We Thought We Knew, Lemma A.10:
-- https://hexagonmath.org/pdf/2612.04265v1#page=45
--
-- Non-collinear S: `A10EdgeTotal.compare‴` compares the excesses of S and S ∪ {L, R}.
-- Collinear S: on the line y = cy by `Line⁺.colData-of⁺`, off it by `A10ColOffData.colData-off`.
--
-- The proof is over a variable M. At M = Rad the comparison of two copies of the ordered group of lengths
-- unfolds Rad; the field `Hy` alone then takes 20 s and 2.5 GB. `A10AllFinal4` and `A10AllFinal6` are
-- instances.
open import Algebra.Structures using (IsCommutativeRing)
open import Arithmetic.A10Limit using (HasRoots; module Unique)
open import Arithmetic.NoInfinitesimals using (NoInfinitesimals)
open import Arithmetic.OrderedDomain using (OrderedDomain)
open import Arithmetic.OrderedDomainLength using (Embedding; module Lengths)
open import Arithmetic.ProjectionChain using (Vec)
open import Data.List.Base using (List; _∷_)
open import Data.Product.Base using (Σ; proj₁; proj₂)
open import Data.Rational.Base using (ℚ; 0ℚ) renaming (_<_ to _<ℚ_)

module Arithmetic.A10AllGeneral (M : OrderedDomain) (EM : Embedding M)
  (NI : NoInfinitesimals (Lengths.group M EM) (Embedding.ι EM)) (hr : HasRoots M EM)
  (total : ∀ v → Σ (OrderedDomain.Carrier M) (Lengths.IsLenK M EM v))
  (cx cy ρ : ℚ) (0<ρ : 0ℚ <ℚ ρ) (x : Vec) (xs : List Vec) where

open import Arithmetic.A10Collinear using (module Line)
open import Arithmetic.A10Collinear⁺ using (module Line⁺)
import Arithmetic.A10ColOffData as ColOff
import Arithmetic.A10EdgeTotal as EdgeTotal
open import Arithmetic.A10Finite using (RatHull; Measured; InSquare; far-set)
open import Arithmetic.A6toA10 using (module Assemble)
import Arithmetic.ListPrice as LP
open import Arithmetic.PlanarEdgeSeparation using (NonCollinear)
open import Data.List.Membership.Propositional.Properties using (∈-++⁺ˡ)
import Data.List.Relation.Unary.All as All
import Data.Rational.Properties as Q
open import Relation.Binary.PropositionalEquality using (_≡_; sym; cong₂; subst₂)
open import Relation.Nullary using (¬_; Dec; yes; no)
open import Relation.Nullary.Decidable using (map′)

private
  module RD = OrderedDomain M
  module Len = Lengths M EM
  module A = Assemble M EM cx cy ρ 0<ρ
  module Ln = Line M EM cx cy ρ 0<ρ
  module Lp = Line⁺ M EM cx cy ρ 0<ρ
  module CO = ColOff M EM NI hr total cx cy ρ 0<ρ x xs
  module ET = EdgeTotal M EM NI hr total

  S : List Vec
  S = x ∷ xs

  online? : ∀ Z → Dec (Ln.OnLine Z)
  online? Z = map′ (λ a m → All.lookup a m) All.tabulate (All.all? (λ z → proj₂ z Q.≟ cy) Z)

record Hyps⁺⁺ : Set₁ where
  field
    δL : List Vec → RD.Carrier
    listPrice : LP.ListPrice Len.group δL
    -- leaf law, Euclidean price laws, converse laws and crossing edges (A9Induction.Hyp‴)
    Hy : CO.HypU δL listPrice
    -- the price of Assemble (monotone, wire law) is the list price δL
    P : A.Price
    price-eq : ∀ Z → A.Price.price P Z ≡ δL Z
    -- Lemmas A.8 and A.9 in one dimension, for sets on the line y = cy
    laws1D : Lp.PriceLaws1D⁺ P
    -- eL {p, q} ≤ 0; with Hy it gives e S ≤ e S′ for collinear S (A10FlatGen.flat-gen)
    pair-wire : CO.WireU δL listPrice

-- `Hyps⁺⁺` with `cut-sub` for all cuts, not only those with a common point.
record Hyps⁗ : Set₁ where
  field
    δL : List Vec → RD.Carrier
    listPrice : LP.ListPrice Len.group δL
    Hy : CO.HypU δL listPrice
    P : A.Price
    price-eq : ∀ Z → A.Price.price P Z ≡ δL Z
    laws1D : Ln.PriceLaws1D P
    pair-wire : CO.WireU δL listPrice

weaken : Hyps⁗ → Hyps⁺⁺
weaken H = record
  { δL = δL ; listPrice = listPrice ; Hy = Hy ; P = P ; price-eq = price-eq
  ; laws1D = Lp.weaken laws1D ; pair-wire = pair-wire }
  where open Hyps⁗ H

-- Fields whose satisfiability is not established: `Lp.PriceLaws1D⁺.flat≤` (flat bound of Lemma A.9),
-- the AddPoint / Sub laws inside `Hy` and `pair-wire`, and strict convexity (between-geom) in `Hy`.
-- This record only names them; it is not a hypothesis of Lemma A.10.
record OpenForSatisfiability (H : Hyps⁺⁺) : Set₁ where
  open Hyps⁺⁺ H
  field
    flat≤-sat : ∀ {Z} → Ln.OnLine Z → RD._≤_ (A.Price.price P Z) (Ln.w Z)
    addpoint-sub-sat : CO.HypU δL listPrice
    between-geom-sat : CO.WireU δL listPrice

module Proof (measured : ∀ {Z} (R : RatHull Z) → Measured M EM R)
  (inbox : InSquare cx cy ρ S)
  (RS : NonCollinear S → RatHull S)
  (RB : NonCollinear S → ∀ ε (0<ε : 0ℚ <ℚ ε) → RatHull (far-set cx cy ρ 0<ρ S ε 0<ε))
  (H : Hyps⁺⁺) where
  open Hyps⁺⁺ H

  -- the comparison of excesses for non-collinear S, in the hulls measured by `measured`
  cmp : (nc : NonCollinear S) → ∀ ε (0<ε : 0ℚ <ℚ ε) →
    RD._≤_ (RD._+_ (Measured.W (measured (RS nc))) (A.Price.price P (far-set cx cy ρ 0<ρ S ε 0<ε)))
           (RD._+_ (Measured.W (measured (RB nc ε 0<ε))) (A.Price.price P S))
  cmp nc ε 0<ε = subst₂ RD._≤_
    (cong₂ RD._+_ (sym (Unique.W-unique M EM (measured (RS nc)) (ET.measured-total (RS nc)))) (sym (price-eq _)))
    (cong₂ RD._+_ (sym (Unique.W-unique M EM (measured (RB nc ε 0<ε)) (ET.measured-total (RB nc ε 0<ε)))) (sym (price-eq _)))
    (ET.compare‴ δL listPrice (CO.hyp-use Hy) {x} {xs} {x} nc (λ m → ∈-++⁺ˡ m) (RS nc) (RB nc ε 0<ε))

  flat-cmp-of : ¬ NonCollinear S → CO.FlatCmpU δL listPrice
  flat-cmp-of ¬nc = CO.flat-cmp-gen δL listPrice Hy pair-wire ¬nc

  -- off the line y = cy: the off-line witness is the negation of `OnLine`
  col-off-of : ¬ NonCollinear S → ¬ Ln.OnLine S → A.Col.ColData P S
  col-off-of ¬nc off = CO.colData-off inbox off δL listPrice P price-eq (flat-cmp-of ¬nc) (CO.hex-off-wrap inbox off δL listPrice)

  col-case-of : ¬ NonCollinear S → Dec (Ln.OnLine S) → A.Col.ColData P S
  col-case-of ¬nc (yes onl) = Lp.For⁺.colData-of⁺ x xs inbox onl P laws1D
  col-case-of ¬nc (no off) = col-off-of ¬nc off

  col-case : ¬ NonCollinear S → A.Col.ColData P S
  col-case ¬nc = col-case-of ¬nc (online? S)
