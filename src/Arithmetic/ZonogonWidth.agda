{-# OPTIONS --safe --without-K #-}
-- The directional width of a polygon is a sum over its edges (Cauchy–zonogon identity).
--
-- For an angle-sorted polygon P walked from p, with vertex list V = vertices p (edges P):
--
--   wid-vertices   wid u V = ½ Σᵢ |⟨u,eᵢ⟩|                (width of conv V in direction u)
--   wDir-vertices  wDir D V = ½ Σᵢ cab D eᵢ,   cab D e = Σ_{(u,c)∈D} c·|⟨u,e⟩|.
--
-- The first is Arithmetic.PolygonWidthIdentity.width-identity with the finite-list support
-- value `supp` of Arithmetic.DirectionalWidth in place of the walk maximum `h`.
-- The second sums it with weights: wDir is a sum over edges of the per-edge cost `cab D`.
-- Reference: Schneider, Convex Bodies: The Brunn–Minkowski Theory, §3.5 (zonoids; the
-- support function of a zonotope Σ[0,eᵢ] is ½ Σ|⟨u,eᵢ⟩| after centring).
module Arithmetic.ZonogonWidth where

open import Arithmetic.ChainSpread using (absSum)
open import Arithmetic.ConvexSplit using (Point)
open import Arithmetic.DirectionalWidth using (supp; maxOf; wid; wDir; Weights; neg)
open import Arithmetic.PolygonWidthIdentity using (h; h-char; width-identity; ½)
open import Arithmetic.ProjectionChain using (edges; vertices; dot)
open import Arithmetic.RationalOrderedDomain using (ℚ-domain)
open import Arithmetic.SupportFunction using (IsMax)
open import Arithmetic.WeightedSum ℚ-domain using (weighted; weighted-edges)
open import Data.List.Base using (List; []; _∷_; map; foldr)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.All as All using (All)
open import Data.List.Relation.Unary.Any using (here)
open import Data.Rational.Base using (ℚ; 0ℚ; _+_; _*_; ∣_∣)
import Data.Rational.Properties as Q
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂)

private
  head-mem : ∀ p es → p ∈ vertices p es
  head-mem p []       = here refl
  head-mem p (_ ∷ es) = here refl

supp-vertices : ∀ u P p → supp u (vertices p (edges P)) ≡ h P p u
supp-vertices u P p = sym (h-char P p u bd att)
  where
  M = IsMax.bound (maxOf u (head-mem p (edges P)))
  bd = All.tabulate (λ m → IsMax.bound (maxOf u (head-mem p (edges P))) m)
  att = IsMax.attained (maxOf u (head-mem p (edges P)))

wid-vertices : ∀ P p u → wid u (vertices p (edges P)) ≡ ½ * absSum (map (dot u) (edges P))
wid-vertices P p u = trans (cong₂ _+_ (supp-vertices u P p) (supp-vertices (neg u) P p)) (width-identity P p u)

-- Per-edge cost of a weight list.
cab : Weights → Point → ℚ
cab D e = weighted D (λ u → ∣ dot u e ∣)

sumL : List ℚ → ℚ
sumL = foldr _+_ 0ℚ

absSum-map : ∀ u es → absSum (map (dot u) es) ≡ sumL (map (λ e → ∣ dot u e ∣) es)
absSum-map u []       = refl
absSum-map u (e ∷ es) = cong (∣ dot u e ∣ +_) (absSum-map u es)

wDir-vertices : ∀ D P p → wDir D (vertices p (edges P)) ≡ ½ * sumL (map (cab D) (edges P))
wDir-vertices D P p = weighted-edges D ½ (λ u e → ∣ dot u e ∣) (edges P) λ u →
  trans (wid-vertices P p u) (cong (½ *_) (absSum-map u (edges P)))
