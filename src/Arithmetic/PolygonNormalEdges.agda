{-# OPTIONS --safe --without-K #-}
-- Normalised edge list of a polygon, up to the sign of each edge.
--
-- For a Polygon P, `symEdges P` merges the upper edges `up P` with the
-- reflected lower edges `map neg (lo P)`. All entries are Upper and the list
-- is sorted by the weak angular order. `normEdges P = mergeAdj (symEdges P)` is
-- strictly sorted: its entries have pairwise distinct directions, and the
-- entry in a given direction is the sum of all edges of P parallel to it,
-- reflected into the upper half-plane.
--
--   normEdges-strict   AllPairs Strict (normEdges P);
--   normEdges-A        Σ|⟨u,·⟩| over normEdges P equals that over edges P;
--   normEdges-Per      Per (edges P) p ⇒ Per (normEdges P) p  (homogeneous length).
--
-- Splitting an edge changes `edges P` but not `normEdges P`.
module Arithmetic.PolygonNormalEdges where

open import Arithmetic.AngularOrder using (sorted-trans)
open import Arithmetic.ChainSpread using (absSum)
open import Arithmetic.LengthHomogeneity using (Homogeneous)
open import Arithmetic.LengthLaws using (LengthLaws)
open import Arithmetic.OrderedGroup using (OrderedAbelianGroup; Scaling)
open import Arithmetic.ParallelMerge
open import Arithmetic.ParallelMergePer using (mergeAdj-Per)
open import Arithmetic.ParallelUnique using (A)
open import Arithmetic.PolygonMerge using (merge; merge-perm; merge-all; merge-sorted)
open import Arithmetic.PolygonPerimeter using (Per)
open import Arithmetic.PolygonSum using (cross-neg; per-perm)
open import Arithmetic.ProjectionChain
open import Arithmetic.UpperGeometry using (Strict)
open import Data.List.Base using (List; []; _∷_; _++_; map)
open import Data.List.Properties using (map-++)
open import Data.List.Relation.Binary.Permutation.Propositional using (_↭_; refl; prep; swap; trans; ↭-sym)
open import Data.List.Relation.Binary.Permutation.Propositional.Properties using (++⁺ˡ) renaming (map⁺ to perm-map)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
import Data.List.Relation.Unary.All as All
open import Data.List.Relation.Unary.All.Properties using () renaming (map⁺ to all-map⁺)
open import Data.List.Relation.Unary.AllPairs using (AllPairs; []; _∷_)
open import Data.Rational.Base using (ℚ; 0ℚ; _+_; _*_; ∣_∣; -_; _≤_)
open import Data.Product.Base using (_,_)
import Data.Rational.Properties as Q
open import Data.Rational.Tactic.RingSolver using (solve-∀)
open import Level using () renaming (zero to lzero)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; cong; cong₂; subst) renaming (trans to ≡-trans)

symEdges normEdges : Polygon → List Vec
symEdges P = merge (up P) (map neg (lo P))
normEdges P = mergeAdj (symEdges P)

private
  neg-sorted : ∀ {x xs} → All (Sorted x) xs → All (Sorted (neg x)) (map neg xs)
  neg-sorted {x} {xs} h = all-map⁺ {P = Sorted (neg x)} {f = neg} h′
    where
    h′ : All (λ y → Sorted (neg x) (neg y)) xs
    h′ = All.map (λ {y} s → subst (0ℚ ≤_) (sym (cross-neg x y)) s) h

  lo-neg-sorted : ∀ {xs} → AllPairs Sorted xs → AllPairs Sorted (map neg xs)
  lo-neg-sorted [] = []
  lo-neg-sorted {x ∷ xs} (h ∷ t) = neg-sorted {x} {xs} h ∷ lo-neg-sorted t

symEdges-upper : ∀ P → All Upper (symEdges P)
symEdges-upper P = merge-all (up-upper P) (all-map⁺ (lo-upper P))

symEdges-sorted : ∀ P → AllPairs Sorted (symEdges P)
symEdges-sorted P = merge-sorted sorted-trans (up-upper P) (all-map⁺ (lo-upper P)) (lo-neg-sorted (lo-sorted P))

normEdges-upper : ∀ P → All Upper (normEdges P)
normEdges-upper P = mergeAdj-upper (symEdges-upper P)

normEdges-strict : ∀ P → AllPairs Strict (normEdges P)
normEdges-strict P = mergeAdj-strict (symEdges-upper P) (symEdges-sorted P)

------------------------------------------------------------------------
-- Absolute projections

private
  absSum-↭ : ∀ {as bs : List ℚ} → as ↭ bs → absSum as ≡ absSum bs
  absSum-↭ refl = refl
  absSum-↭ (prep x p) = cong (∣ x ∣ +_) (absSum-↭ p)
  absSum-↭ (swap x y p) = ≡-trans (cong (∣ x ∣ +_) (cong (∣ y ∣ +_) (absSum-↭ p))) (lem ∣ x ∣ ∣ y ∣ _)
    where
    lem : ∀ a b s → a + (b + s) ≡ b + (a + s)
    lem = solve-∀
  absSum-↭ (trans p q) = ≡-trans (absSum-↭ p) (absSum-↭ q)

  A-++ : ∀ u xs ys → A u (xs ++ ys) ≡ A u xs + A u ys
  A-++ u [] ys = sym (Q.+-identityˡ _)
  A-++ u (x ∷ xs) ys = ≡-trans (cong (∣ dot u x ∣ +_) (A-++ u xs ys)) (sym (Q.+-assoc ∣ dot u x ∣ (A u xs) (A u ys)))

  dot-neg : ∀ u x → dot u (neg x) ≡ - dot u x
  dot-neg (u₁ , u₂) (x₁ , x₂) = lem u₁ u₂ x₁ x₂
    where
    lem : ∀ u₁ u₂ x₁ x₂ → u₁ * (- x₁) + u₂ * (- x₂) ≡ - (u₁ * x₁ + u₂ * x₂)
    lem = solve-∀

  A-neg : ∀ u xs → A u (map neg xs) ≡ A u xs
  A-neg u [] = refl
  A-neg u (x ∷ xs) = cong₂ _+_ (≡-trans (cong ∣_∣ (dot-neg u x)) (Q.∣-p∣≡∣p∣ (dot u x))) (A-neg u xs)

-- Merging and reflecting do not change Σ|⟨u,·⟩|.
symEdges-A : ∀ u P → A u (symEdges P) ≡ A u (edges P)
symEdges-A u P = ≡-trans (absSum-↭ (perm-map (dot u) (merge-perm (up P) (map neg (lo P)))))
  (≡-trans (A-++ u (up P) (map neg (lo P))) (≡-trans (cong (A u (up P) +_) (A-neg u (lo P))) (sym (A-++ u (up P) (lo P)))))

normEdges-A : ∀ u P → A u (normEdges P) ≡ A u (edges P)
normEdges-A u P = ≡-trans (mergeAdj-abs u (symEdges-upper P)) (symEdges-A u P)

------------------------------------------------------------------------
-- Perimeter

module _ (G : OrderedAbelianGroup lzero lzero) (L : LengthLaws G) (S : Scaling G) (H : Homogeneous G L S) where
  open LengthLaws L using (len-neg)

  private
    per-neg-tail : ∀ xs {ys p} → Per G L (xs ++ ys) p → Per G L (xs ++ map neg ys) p
    per-neg-tail [] r = per-neg r
      where
      per-neg : ∀ {es p} → Per G L es p → Per G L (map neg es) p
      per-neg Per.nil = Per.nil
      per-neg (Per.cons l r) = Per.cons (len-neg l) (per-neg r)
    per-neg-tail (x ∷ xs) (Per.cons l r) = Per.cons l (per-neg-tail xs r)

  normEdges-Per : ∀ P {p} → Per G L (edges P) p → Per G L (normEdges P) p
  normEdges-Per P r = mergeAdj-Per G L S H (symEdges-upper P)
    (per-perm G L (↭-sym (merge-perm (up P) (map neg (lo P)))) (per-neg-tail (up P) r))
