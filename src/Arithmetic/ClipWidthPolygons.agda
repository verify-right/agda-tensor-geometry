{-# OPTIONS --safe --without-K #-}
-- The width identity A.6(c) for polygons, given angle-sorted polygons of the
-- two pieces.
--
-- Let X cut the closed walk D ++ U of a polygon P. Suppose polygons Q⁺ and Q⁻
-- have the same edges, up to permutation and zero edges (`dropZero`), as the
-- kept walk `clipped X` and the cut-off walk `run X` closed by its chord. Theorem `clip-width-polygons`:
--
--     width Q⁺ + width Q⁻ ≡ width P + ‖chord‖.
--
-- This is Arithmetic.ClipCutIdentity.clip-width-identity with each perimeter
-- identified with a polygon width through `perF-Per` and `per-perm`. Nothing
-- here uses the convexity of the clipped walk; that enters only when the
-- polygons are tied to hulls (`ClippedPolygons`, Arithmetic.ClipWidthCut).
module Arithmetic.ClipWidthPolygons where

open import Arithmetic.ClipCutIdentity using (clip-width-identity)
open import Arithmetic.ClipDecomp using (Cut)
open import Arithmetic.ClipPerimeter using (run; clipped)
open import Arithmetic.ConvexSplit using (Point)
open import Arithmetic.Halving using (DistribOverSum)
open import Arithmetic.LengthHomogeneity using (Homogeneous)
open import Arithmetic.LengthLaws using (LengthLaws)
open import Arithmetic.OrderedGroup using (OrderedAbelianGroup; Scaling)
open import Arithmetic.PolygonNormalize using (dropZero; dropZero-Per)
open import Arithmetic.PolygonPerimeter using (Per; per-unique; sumV; module Width)
open import Arithmetic.PolygonSum using (per-perm)
open import Arithmetic.PolygonWidth using (width; perF-Per)
open import Arithmetic.ProjectionChain using (Polygon; edges; Vec; neg)
open import Data.List.Base using (List; []; _∷_; _++_)
open import Data.List.Relation.Binary.Permutation.Propositional using (_↭_; ↭-sym)
open import Data.Product.Base using (_×_; _,_; ∃; proj₁; proj₂)
open import Level using () renaming (zero to lzero)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂)

module _ (G : OrderedAbelianGroup lzero lzero) (L : LengthLaws G) (S : Scaling G)
         (D : DistribOverSum G S) (H : Homogeneous G L S)
         (ℓ : Point → OrderedAbelianGroup.Carrier G) (isℓ : ∀ e → LengthLaws.IsLen L e (ℓ e))
         (total : ∀ v → ∃ λ a → LengthLaws.IsLen L v a) where
  open OrderedAbelianGroup G
  open Width G L S D using (W)

  -- A polygon with the edges of a walk has the width of the walk.
  width-perm : ∀ {es p} (Q : Polygon) → edges Q ↭ es → Per G L es p → width G L S D ℓ isℓ Q ≡ W p
  width-perm Q perm P = cong W (per-unique G L (per-perm G L perm (perF-Per G L S D ℓ isℓ (edges Q))) P)

  -- Theorem (A.6(c) for polygons).
  clip-width-polygons : ∀ {u c p₀ D′ U′} (X : Cut u c p₀ D′ U′) (P Q⁺ Q⁻ : Polygon) →
    edges P ↭ D′ ++ U′ → edges Q⁺ ↭ dropZero (clipped X) → edges Q⁻ ↭ dropZero (run X ++ neg (sumV (run X)) ∷ []) →
    ∃ λ l → LengthLaws.IsLen L (sumV (run X)) l ×
      (width G L S D ℓ isℓ Q⁺ + width G L S D ℓ isℓ Q⁻ ≡ width G L S D ℓ isℓ P + l)
  clip-width-polygons X P Q⁺ Q⁻ pP p⁺ p⁻ =
    finish P Q⁺ Q⁻ pP p⁺ p⁻ (clip-width-identity G L S D H total X)
    where
    -- Generic in the walks; instantiated at the cut only through `X`.
    finish : ∀ {zs ks cs v} (P Q⁺ Q⁻ : Polygon) →
      edges P ↭ zs → edges Q⁺ ↭ dropZero cs → edges Q⁻ ↭ dropZero ks →
      (∃ λ a⁺ → ∃ λ a⁻ → ∃ λ az → ∃ λ l →
        Per G L cs a⁺ × Per G L ks a⁻ × Per G L zs az × LengthLaws.IsLen L v l × (W a⁺ + W a⁻) ≡ (W az + l)) →
      ∃ λ l → LengthLaws.IsLen L v l ×
        (width G L S D ℓ isℓ Q⁺ + width G L S D ℓ isℓ Q⁻ ≡ width G L S D ℓ isℓ P + l)
    finish P Q⁺ Q⁻ pP p⁺ p⁻ (a⁺ , a⁻ , az , l , A⁺ , A⁻ , AZ , C , eq) =
      l , C , trans (cong₂ _+_ (width-perm Q⁺ p⁺ (dropZero-Per G L A⁺)) (width-perm Q⁻ p⁻ (dropZero-Per G L A⁻)))
        (trans eq (cong (_+ l) (sym (width-perm P pP AZ))))
