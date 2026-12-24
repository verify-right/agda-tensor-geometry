{-# OPTIONS --safe --without-K #-}
-- Lemma A.10 in Rad: `A10AllFinal2` with the 1-D laws for cuts through a common point.
--
-- Eto, The Integers We Thought We Knew, Lemma A.10:
-- https://hexagonmath.org/pdf/2612.04265v1#page=45
--
-- `A10AllFinal2.Hyps‴.laws1D : PriceLaws1D P` is inconsistent with `pair-wire` and `price-eq`
-- (`Arithmetic.PriceLaws1DWire.Hyps-⊥`). `Hyps⁺` replaces it by `Line⁺.PriceLaws1D⁺ P`, whose cut-sub
-- is required only for cuts with a common point (`A10Collinear⁺`). All other fields are those of `Hyps‴`.
open import Arithmetic.A10FlatOffline using (module Flat)
open import Arithmetic.A10Collinear using (module Line)
open import Arithmetic.A10Collinear⁺ using (module Line⁺)
import Arithmetic.A10AllFinal2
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
import Arithmetic.ListPriceCutSub as CS0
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

module Arithmetic.A10AllFinal5 (cx cy ρ : ℚ) (0<ρ : 0ℚ <ℚ ρ) (x : Vec) (xs : List Vec)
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

  online? : ∀ Z → Dec (Ln.OnLine Z)
  online? Z with All.all? (λ z → proj₂ z Q.≟ cy) Z
  ... | yes a = yes (λ m → All.lookup a m)
  ... | no ¬a = no (λ h → ¬a (All.tabulate h))

private module CS = CS0 G
private module F2 = Arithmetic.A10AllFinal2 cx cy ρ 0<ρ x xs inbox RS RB
private module Lp = Line⁺ Rad Rad-embedding cx cy ρ 0<ρ

-- cut-sub for cuts through a common point follows from the list price laws (`ListPriceCutSub`);
-- only the flat bound of Lemma A.9 remains to be assumed.
laws⁺-of : ∀ {δL} (lp : LP.ListPrice G δL) (P : A.Price) → (∀ Z → A.Price.price P Z ≡ δL Z) →
  (∀ {Z} → Ln.OnLine Z → RD._≤_ (A.Price.price P Z) (Ln.w Z)) → Lp.PriceLaws1D⁺ P
laws⁺-of {δL} lp P eq flat = record { cut-sub = cs ; flat≤ = flat }
  where
  open Lp using (Cut⁺)
  cs : ∀ {Z Z′ Z⁻} → Cut⁺ Z Z′ Z⁻ → RD._≤_ (A.Price.price P Z) (RD._+_ (A.Price.price P Z′) (A.Price.price P Z⁻))
  cs c = subst₂ RD._≤_ (sym (eq _)) (sym (cong₂ RD._+_ (eq _) (eq _)))
    (CS.cut-sub lp (λ m → subst₂ RD._≤_ (eq _) (eq _) (A.Price.mono P m)) (Cut⁺.cover c) (proj₁ (proj₂ (Cut⁺.common c))) (proj₂ (proj₂ (Cut⁺.common c))))

record Hyps⁺ : Set₁ where
  field
    δL : List Vec → RD.Carrier
    listPrice : LP.ListPrice G δL
    Hy : F2.Hy‴T δL listPrice
    P : A.Price
    price-eq : ∀ Z → A.Price.price P Z ≡ δL Z
    -- Lemmas A.8 (cuts through a common point) and A.9 in one dimension
    laws1D : Lp.PriceLaws1D⁺ P
    pair-wire : F2.PairWireT δL listPrice
    col-off : F2.FlatCmpT δL listPrice → ¬ NonCollinear S → ¬ Ln.OnLine S → A.Col.ColData P S

module _ (H : Hyps⁺) where
  open Hyps⁺ H

  private
    cmp : (nc : NonCollinear S) → ∀ ε (0<ε : 0ℚ <ℚ ε) →
      RD._≤_ (RD._+_ (Measured.W (measured-rad (RS nc))) (A.Price.price P (far-set cx cy ρ 0<ρ S ε 0<ε)))
             (RD._+_ (Measured.W (measured-rad (RB nc ε 0<ε))) (A.Price.price P S))
    cmp nc ε 0<ε = subst₂ RD._≤_
      (cong₂ RD._+_ (sym (Unique.W-unique Rad Rad-embedding (measured-rad (RS nc)) (measured-total (RS nc)))) (sym (price-eq _)))
      (cong₂ RD._+_ (sym (Unique.W-unique Rad Rad-embedding (measured-rad (RB nc ε 0<ε)) (measured-total (RB nc ε 0<ε)))) (sym (price-eq _)))
      (RE.compare‴ δL listPrice (F2.hy‴ Hy) {x} {xs} {x} nc (λ m → ∈-++⁺ˡ m) (RS nc) (RB nc ε 0<ε))

    flat-cmp-of : ¬ NonCollinear S → F2.FlatCmpT δL listPrice
    flat-cmp-of ¬nc = F2.flat-cmp-wrap δL listPrice Hy pair-wire ¬nc

    col-case : ¬ NonCollinear S → A.Col.ColData P S
    col-case ¬nc with online? S
    ... | yes onl = Lp.For⁺.colData-of⁺ x xs inbox onl P laws1D
    ... | no off = col-off (flat-cmp-of ¬nc) ¬nc off

  -- Lemma A.10 in Rad: W_S ≤ price S.
  a10-all⁺ : RD._≤_ (Final.width Rad Rad-embedding cx cy ρ 0<ρ x xs inbox RS RB (H-rad cx cy ρ 0<ρ x xs inbox RS RB P cmp col-case)) (A.Price.price P S)
  a10-all⁺ = a10-rad cx cy ρ 0<ρ x xs inbox RS RB P cmp col-case
