{-# OPTIONS --safe --without-K #-}
-- ColData for collinear S off the line y = cy, generic in the ordered domain M.
--
-- Eto, The Integers We Thought We Knew, Lemma A.10:
-- https://hexagonmath.org/pdf/2612.04265v1#page=45
--
-- Data of Arithmetic.A6toA10.Assemble.Col.ColData for a price P that agrees with a list price δL:
--   w      the width wL of the hull polygon of a list (on a flat S it is the width of the segment, A.6(b));
--   R′     R′ Z Z′ := e Z′ ≤ e Z, so `step` is the identity;
--   trace  one step S′ → S: the comparison e S ≤ e S′ (`A10FlatGen.FlatCmp`), with Z_k = S;
--   hex    `ColOffHexProof.hex-off`.
-- `HexOffT` is opaque, so that clients do not normalise the type `ColOffHexProof.HexOff`
-- at concrete M.
open import Algebra.Structures using (IsCommutativeRing)
import Arithmetic.A10FlatGen as FlatGen
open import Arithmetic.A10Compare using (module Excess)
open import Arithmetic.A10Finite using (InSquare; far-set)
open import Arithmetic.A9Induction using (module Over‴)
open import Arithmetic.A10Limit using (HasRoots)
open import Arithmetic.A6toA10 using (module Assemble)
import Arithmetic.ColOffHexProof as HexProof
open import Arithmetic.EdgeCutLists using (module Over)
open import Arithmetic.Halving using (DistribOverSum)
import Arithmetic.ListPrice as LP
open import Arithmetic.NoInfinitesimals using (NoInfinitesimals)
open import Arithmetic.OrderedDomain using (OrderedDomain; module Lemmas)
open import Arithmetic.OrderedDomainLength using (Embedding; module Lengths)
open import Arithmetic.PlanarEdgeSeparation using (NonCollinear)
open import Arithmetic.ProjectionChain using (Vec)
open import Data.List.Base using (List; _∷_)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.Product.Base using (Σ; proj₁; proj₂)
open import Data.Rational.Base using (ℚ; 0ℚ) renaming (_<_ to _<ℚ_)
open import Relation.Binary.Construct.Closure.ReflexiveTransitive using (_◅_) renaming (ε to nil)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; subst₂; cong)
open import Relation.Nullary using (¬_)

module Arithmetic.A10ColOffData (M : OrderedDomain) (EM : Embedding M)
  (NI : NoInfinitesimals (Lengths.group M EM) (Embedding.ι EM)) (hr : HasRoots M EM)
  (total : ∀ v → Σ (OrderedDomain.Carrier M) (Lengths.IsLenK M EM v))
  (cx cy ρ : ℚ) (0<ρ : 0ℚ <ℚ ρ) (x : Vec) (xs : List Vec) where

private
  module RD = OrderedDomain M
  module Len = Lengths M EM
  open Embedding EM using (ι)
  G = Len.group
  Lg = Len.lengths
  Sc = Len.scaling
  S : List Vec
  S = x ∷ xs

  D : DistribOverSum G Sc
  D a u v = IsCommutativeRing.distribˡ RD.isCommutativeRing (ι a) u v

  ℓ : Vec → RD.Carrier
  ℓ e = proj₁ (total e)

  isℓ : ∀ e → Len.IsLenK e (ℓ e)
  isℓ e = proj₂ (total e)

  module A = Assemble M EM cx cy ρ 0<ρ
  module FG = FlatGen M EM total D ℓ isℓ

-- Opaque names of the hypotheses, so that clients at concrete M never normalise them.
opaque
  HypU : ∀ δL → LP.ListPrice G δL → Set
  HypU δL lp = FG.Hyp δL lp

  WireU : ∀ δL → LP.ListPrice G δL → Set
  WireU δL lp = FG.Wire δL lp

  FlatCmpU : ∀ δL → LP.ListPrice G δL → Set
  FlatCmpU δL lp = FG.FlatCmp δL lp cx cy ρ 0<ρ S

opaque
  unfolding HypU
  hyp-use : ∀ {δL} {lp : LP.ListPrice G δL} → HypU δL lp →
    Over‴.Hyp‴ G Lg Sc D Len.homogeneous ℓ isℓ total δL lp
  hyp-use h = h

opaque
  unfolding HypU WireU FlatCmpU
  flat-cmp-gen : ∀ δL (lp : LP.ListPrice G δL) → HypU δL lp → WireU δL lp → ¬ NonCollinear S → FlatCmpU δL lp
  flat-cmp-gen δL lp h w ¬nc = FG.flat-gen δL lp h w cx cy ρ 0<ρ x xs ¬nc

module _ (inbox : InSquare cx cy ρ S) (off : ¬ (∀ {z} → z ∈ S → proj₂ z ≡ cy)) where
  opaque
    HexOffT : ∀ δL → LP.ListPrice G δL → Set
    HexOffT δL lp = HexProof.HexOff M EM NI hr total cx cy ρ 0<ρ x xs inbox off δL lp

  opaque
    unfolding HexOffT
    hex-off-wrap : ∀ δL (lp : LP.ListPrice G δL) → HexOffT δL lp
    hex-off-wrap δL lp = HexProof.hex-off M EM NI hr total cx cy ρ 0<ρ x xs inbox off δL lp

  opaque
    unfolding HexOffT
    hex-use : ∀ δL (lp : LP.ListPrice G δL) → HexOffT δL lp → HexProof.HexOff M EM NI hr total cx cy ρ 0<ρ x xs inbox off δL lp
    hex-use δL lp h = h

  opaque
    unfolding FlatCmpU
    flat-use : ∀ {δL} {lp : LP.ListPrice G δL} → FlatCmpU δL lp → FG.FlatCmp δL lp cx cy ρ 0<ρ S
    flat-use h = h

  module _ (δL : List Vec → RD.Carrier) (lp : LP.ListPrice G δL) (P : A.Price)
    (price-eq : ∀ Z → A.Price.price P Z ≡ δL Z) where
    private module O = Over G Lg Sc D Len.homogeneous ℓ isℓ total δL lp

    colData-off : FlatCmpU δL lp → HexOffT δL lp → A.Col.ColData P S
    colData-off flat hex = record
      { w = O.wL
      ; R′ = λ Z Z′ → RD._≤_ (RD._+_ (O.wL Z′) (RD.-_ (A.Price.price P Z′))) (RD._+_ (O.wL Z) (RD.-_ (A.Price.price P Z)))
      ; step = λ h → h
      ; trace = λ ε 0<ε → record
        { Z_k = S
        ; cuts = cmp ε 0<ε ◅ nil
        ; same = refl }
      ; hex = λ ε 0<ε la → hex-use δL lp hex ε 0<ε la
      }
      where
      cmp : ∀ ε (0<ε : 0ℚ <ℚ ε) →
        RD._≤_ (RD._+_ (O.wL S) (RD.-_ (A.Price.price P S)))
               (RD._+_ (O.wL (far-set cx cy ρ 0<ρ S ε 0<ε)) (RD.-_ (A.Price.price P (far-set cx cy ρ 0<ρ S ε 0<ε))))
      cmp ε 0<ε = subst₂ RD._≤_
        (cong (λ d → RD._+_ (O.wL S) (RD.-_ d)) (sym (price-eq S)))
        (cong (λ d → RD._+_ (O.wL (far-set cx cy ρ 0<ρ S ε 0<ε)) (RD.-_ d)) (sym (price-eq _)))
        (flat-use flat ε 0<ε)
