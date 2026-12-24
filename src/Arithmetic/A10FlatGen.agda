{-# OPTIONS --safe --without-K #-}
-- Lemma A.10, comparison step for collinear S, generic in the ordered domain M.
--
-- Eto, The Integers We Thought We Knew, Lemma A.10:
-- https://hexagonmath.org/pdf/2612.04265v1#page=45
--
-- `A10FlatOffline.a10-flat` with the hypothesis `Over.Hyp` replaced by
-- `Over‴.Hyp‴`: it uses only A9, and A9 is derived by `Over‴.A9-all`. The statement is for
-- `far-set` itself and M is a parameter, because the same steps with concrete Rad
-- arguments exhaust the heap (compare Arithmetic.A10EdgeTotal). D, ℓ and isℓ are parameters so
-- that clients pass their own terms and the checker never compares two unfoldings.
open import Arithmetic.A10Finite using (far-set)
open import Arithmetic.A9Induction using (module Over‴)
open import Arithmetic.A10FlatOffline using (module Flat)
open import Arithmetic.EdgeCutGeometry using (hull-sub)
open import Arithmetic.EdgeCutLists using (module Over)
open import Arithmetic.Halving using (DistribOverSum)
import Arithmetic.ListPrice as LP
open import Arithmetic.OrderedDomain using (OrderedDomain; module Lemmas)
open import Arithmetic.OrderedDomainLength using (Embedding; module Lengths)
open import Arithmetic.PlanarEdgeSeparation using (NonCollinear)
open import Arithmetic.PlanarHullCollinear using (¬nc⇒collinear)
open import Arithmetic.ProjectionChain using (Vec)
open import Algebra.Structures using (IsCommutativeRing)
open import Data.List.Base using (List; _∷_)
open import Data.List.Membership.Propositional.Properties using (∈-++⁺ˡ)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.Any using (here)
open import Data.Product.Base using (Σ; proj₁; proj₂)
open import Data.Rational.Base using (ℚ; 0ℚ) renaming (_<_ to _<ℚ_)
open import Relation.Binary.PropositionalEquality using (refl)
open import Relation.Nullary using (¬_)

module Arithmetic.A10FlatGen (M : OrderedDomain) (EM : Embedding M)
  (total : ∀ v → Σ (OrderedDomain.Carrier M) (Lengths.IsLenK M EM v))
  (D : DistribOverSum (Lengths.group M EM) (Lengths.scaling M EM))
  (ℓ : Vec → OrderedDomain.Carrier M) (isℓ : ∀ e → Lengths.IsLenK M EM e (ℓ e)) where

private
  module RD = OrderedDomain M
  module Len = Lengths M EM
  G = Len.group
  Lg = Len.lengths
  Sc = Len.scaling

module _ (δL : List Vec → RD.Carrier) (P : LP.ListPrice G δL) where
  private
    module O = Over G Lg Sc D Len.homogeneous ℓ isℓ total δL P
    module F = Flat G Lg Sc D Len.homogeneous ℓ isℓ total δL P

  Hyp : Set
  Hyp = Over‴.Hyp‴ G Lg Sc D Len.homogeneous ℓ isℓ total δL P

  Wire : Set
  Wire = F.PairWire

  FlatCmp : (cx cy ρ : ℚ) (0<ρ : 0ℚ <ℚ ρ) (S : List Vec) → Set
  FlatCmp cx cy ρ 0<ρ S = ∀ ε (0<ε : 0ℚ <ℚ ε) → RD._≤_ (O.eL S) (O.eL (far-set cx cy ρ 0<ρ S ε 0<ε))

  -- e S ≤ e S′ for collinear S ∪ far points S′.
  flat-gen : Hyp → Wire →
    ∀ (cx cy ρ : ℚ) (0<ρ : 0ℚ <ℚ ρ) (x : Vec) (xs : List Vec) → ¬ NonCollinear (x ∷ xs) →
    FlatCmp cx cy ρ 0<ρ (x ∷ xs)
  flat-gen Hy pw cx cy ρ 0<ρ x xs ¬nc ε 0<ε =
    ≤-trans (F.eL-collinear pw {x ∷ xs} {x} (¬nc⇒collinear ¬nc) (here refl))
      (Over‴.A9-all G Lg Sc D Len.homogeneous ℓ isℓ total δL P Hy
        {far-set cx cy ρ 0<ρ (x ∷ xs) ε 0<ε} {x} mem)
    where
    open Lemmas M using (≤-trans)
    mem : x ∈ far-set cx cy ρ 0<ρ (x ∷ xs) ε 0<ε
    mem = ∈-++⁺ˡ {xs = x ∷ xs} (here refl)
