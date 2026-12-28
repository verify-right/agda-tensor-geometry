{-# OPTIONS --safe --without-K #-}
-- Unconditional price dominance for the Λ price of a list of at least two sites.
--
-- Let K be an ordered domain with a reciprocal Rc and total lengths tl, and R a hull polygon
-- of the sites x ∷ y ∷ zs with vertices among the sites. The Λ-width of the polygon is half its
-- perimeter in K (Arithmetic.PolygonWidth):
--     hullWidth R = ι ½ · Σ_edges ℓ e.
--
-- Theorem `hull-dominance-Lam-unconditional`. For equal cut ranks,
--       hullWidth R ≤ ev (price rk (x ∷ y ∷ zs)).
-- The width hypothesis of Arithmetic.HullDominance.hull-dominance-Lam is discharged by
-- Arithmetic.HullWidthLam.q-half-per, and 0 ≤ hullWidth R by nonnegative lengths.
module Arithmetic.HullDominanceUnconditional where

import Arithmetic.CroftonEqualRankPrice as ER
import Arithmetic.CroftonTwoSitePrice as TS
import Arithmetic.HullDominance as HD
import Arithmetic.HullWidthLam as HL
open import Arithmetic.HullPolygon using (HullRep)
open import Arithmetic.OrderedDomain using (OrderedDomain; module Lemmas)
open import Arithmetic.OrderedDomainLength using (Embedding; module Lengths)
open import Arithmetic.OrderedDomainInverse using (Inverse)
import Arithmetic.PrimeVecInverseDivMap as ID
import Arithmetic.PrimeVecWeightEv as W
import Arithmetic.PrimeWeightRank as PW
open import Arithmetic.ProjectionChain using (Vec; edges; vertices)
open import Data.List.Base using (List; []; _∷_)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.All using (All)
open import Data.Nat.Base using (ℕ; suc)
open import Data.Nat.Primality using (Prime)
open import Data.Product.Base using (Σ; proj₁; proj₂)
import Data.Rational.Base as ℚ
import Data.Integer.Base
import Data.Nat.Base
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; subst)

module _ (K : OrderedDomain) (E : Embedding K) (Rc : Inverse K)
         (tl : ∀ v → Σ (OrderedDomain.Carrier K) (Lengths.IsLenK K E v))
         (lam : ℕ → OrderedDomain.Carrier K) where
  open OrderedDomain K using (Carrier; 0#; 1#; _≤_; _+_; _*_; ≤-refl; ≤-reflexive; mul⁺)
  open Lemmas K
  open Embedding E using (ι; ι-0; ι-≤)
  open Lengths K E using (IsLenK)

  -- half the perimeter of a polygon, measured by the lengths tl
  hullWidth : ∀ {sites} → HullRep sites → Carrier
  hullWidth R = ι ℚ.½ * HL.per K E Rc (λ e → proj₁ (tl e)) (edges (HullRep.poly R))

  private
    per-nonneg : ∀ es → 0# ≤ HL.per K E Rc (λ e → proj₁ (tl e)) es
    per-nonneg []       = ≤-refl
    per-nonneg (e ∷ es) = add⁺ (IsLenK.nonneg (proj₂ (tl e))) (per-nonneg es)

    ½≥0 : 0# ≤ ι ℚ.½
    ½≥0 = subst (_≤ ι ℚ.½) ι-0 (ι-≤ (ℚ.*≤* (Data.Integer.Base.+≤+ Data.Nat.Base.z≤n)))

  hullWidth-nonneg : ∀ {sites} (R : HullRep sites) → 0# ≤ hullWidth R
  hullWidth-nonneg R = mul⁺ ½≥0 (per-nonneg (edges (HullRep.poly R)))

  hull-dominance-Lam-unconditional :
    (λ≥0 : ∀ p → 0# ≤ lam p) (λ≥1 : ∀ p → Prime p → 1# ≤ lam p) →
    ∀ rk a P x y zs → ER.EqRank rk (suc (suc a)) P → All P (x ∷ y ∷ zs) →
    (R : HullRep (x ∷ y ∷ zs)) →
    (∀ {v} → v ∈ vertices (HullRep.base R) (edges (HullRep.poly R)) → v ∈ (x ∷ y ∷ zs)) →
    hullWidth R ≤ W.ev K E K (ID.divMap K E Rc) (PW.Lam K lam) (TS.WithTotal.price K E tl rk (x ∷ y ∷ zs))
  hull-dominance-Lam-unconditional λ≥0 λ≥1 rk a P x y zs ER ap R vin =
    HD.hull-dominance-Lam K E K tl (ID.divMap K E Rc) lam λ≥0 λ≥1 rk a P x y zs (hullWidth R) ER ap R vin
      (≤-reflexive (sym (HL.q-half-per K E Rc (λ e → proj₁ (tl e)) (edges (HullRep.poly R)))))
      (hullWidth-nonneg R)
