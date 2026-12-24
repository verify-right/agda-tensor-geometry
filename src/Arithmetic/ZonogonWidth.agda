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
open import Arithmetic.ProjectionChain using (Polygon; edges; vertices; dot)
open import Arithmetic.SupportFunction using (IsMax)
open import Data.List.Base using (List; []; _∷_; map)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.All as All using (All)
open import Data.List.Relation.Unary.Any using (here)
open import Data.Product.Base using (_,_; proj₁; proj₂)
open import Data.Rational.Base using (ℚ; 0ℚ; _+_; _*_; ∣_∣)
import Data.Rational.Properties as Q
open import Data.Rational.Tactic.RingSolver using (solve-∀)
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
cab [] e = 0ℚ
cab ((u , c) ∷ D) e = c * ∣ dot u e ∣ + cab D e

sumL : List ℚ → ℚ
sumL [] = 0ℚ
sumL (a ∷ as) = a + sumL as

private
  rearr : ∀ a b x y → (a + b) + (x + y) ≡ (a + x) + (b + y)
  rearr = solve-∀

  comb : ∀ k c a s → c * (k * a) + k * s ≡ k * (c * a + s)
  comb = solve-∀

sum-cab-nil : ∀ es → sumL (map (cab []) es) ≡ 0ℚ
sum-cab-nil [] = refl
sum-cab-nil (e ∷ es) = trans (Q.+-identityˡ _) (sum-cab-nil es)

-- Σᵢ cab ((u,c) ∷ D) eᵢ = c · Σᵢ|⟨u,eᵢ⟩| + Σᵢ cab D eᵢ.
sum-cab : ∀ c u D es → sumL (map (cab ((u , c) ∷ D)) es) ≡ c * absSum (map (dot u) es) + sumL (map (cab D) es)
sum-cab c u D [] = sym (cong₂ _+_ (Q.*-zeroʳ c) refl)
sum-cab c u D (e ∷ es) =
  trans (cong ((c * ∣ dot u e ∣ + cab D e) +_) (sum-cab c u D es))
  (trans (rearr (c * ∣ dot u e ∣) (cab D e) (c * absSum (map (dot u) es)) (sumL (map (cab D) es)))
         (cong₂ _+_ (sym (Q.*-distribˡ-+ c ∣ dot u e ∣ (absSum (map (dot u) es)))) refl))

wDir-vertices : ∀ D P p → wDir D (vertices p (edges P)) ≡ ½ * sumL (map (cab D) (edges P))
wDir-vertices [] P p = sym (trans (cong (½ *_) (sum-cab-nil (edges P))) (Q.*-zeroʳ ½))
wDir-vertices ((u , c) ∷ D) P p =
  trans (cong₂ _+_ (cong (c *_) (wid-vertices P p u)) (wDir-vertices D P p))
  (trans (comb ½ c (absSum (map (dot u) (edges P))) (sumL (map (cab D) (edges P))))
         (cong (½ *_) (sym (sum-cab c u D (edges P)))))
