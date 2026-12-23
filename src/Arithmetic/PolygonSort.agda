{-# OPTIONS --safe --without-K #-}
-- Every closed edge list is the edge list of a Polygon, up to permutation and
-- zero edges.
--
-- Theorem `sort-polygon`. If sumV E ≡ (0,0), there is a Polygon Q with
-- edges Q ↭ dropZero E.
--
-- Proof. Split E by `Upper e`, `Upper (neg e)` (zero edges are dropped),
-- then sort each part by insertion (Arithmetic.PolygonMerge.merge). The
-- weak angular order is transitive on each half-plane
-- (Arithmetic.AngularOrder.sorted-trans, Arithmetic.PolygonSum.lo-trans).
--
-- Scope. This is sorting only. Sorting an arbitrary closed walk changes its
-- vertex hull (Arithmetic.PolygonNormalizeExample); the hull of the sorted
-- polygon is that of the walk only when the walk is already cyclically
-- angle-sorted.
module Arithmetic.PolygonSort where

open import Arithmetic.AngularOrder using (sorted-trans)
open import Arithmetic.ConvexSplit using (Point; add)
open import Arithmetic.PolygonBody using (classify)
open import Arithmetic.PolygonMerge
open import Arithmetic.PolygonNormalize using (dropZero; dropZero-sumV; isZero)
open import Arithmetic.PolygonPerimeter using (sumV)
open import Arithmetic.PolygonSum using (lo-trans; vecSum-++)
open import Arithmetic.ProjectionChain
open import Data.Empty using (⊥; ⊥-elim)
open import Data.List.Base using (List; []; _∷_; _++_)
open import Data.List.Properties using (++-identityʳ)
open import Data.List.Relation.Binary.Permutation.Propositional using (_↭_; refl; prep; swap; trans; ↭-reflexive)
open import Data.List.Relation.Binary.Permutation.Propositional.Properties using (++⁺; shift)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.List.Relation.Unary.AllPairs using (AllPairs; [])
open import Data.Product.Base using (_×_; _,_; ∃)
open import Data.Rational.Base using (ℚ; 0ℚ)
import Data.Rational.Properties as Q
open import Data.Sum.Base using (inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; cong; cong₂) renaming (trans to ≡-trans)
open import Relation.Nullary.Decidable using (yes; no)

private
  dz-yes : ∀ e E → e ≡ (0ℚ , 0ℚ) → dropZero (e ∷ E) ≡ dropZero E
  dz-yes e E z with isZero e
  ... | yes _ = refl
  ... | no nz = ⊥-elim (nz z)

  dz-no : ∀ e E → (e ≡ (0ℚ , 0ℚ) → ⊥) → dropZero (e ∷ E) ≡ e ∷ dropZero E
  dz-no e E nz with isZero e
  ... | yes z = ⊥-elim (nz z)
  ... | no _ = refl

  vecSum≡sumV : ∀ E → vecSum E ≡ sumV E
  vecSum≡sumV [] = refl
  vecSum≡sumV (e ∷ es) = cong (add e) (vecSum≡sumV es)

  vecSum-perm : ∀ {xs ys} → xs ↭ ys → vecSum xs ≡ vecSum ys
  vecSum-perm refl = refl
  vecSum-perm (prep x r) = cong (vplus x) (vecSum-perm r)
  vecSum-perm (swap x y r) =
    ≡-trans (cong (vplus x) (cong (vplus y) (vecSum-perm r)))
    (≡-trans (sym (vplus-assoc x y _))
    (≡-trans (cong (λ t → vplus t _) (vplus-comm x y)) (vplus-assoc y x _)))
  vecSum-perm (trans r s) = ≡-trans (vecSum-perm r) (vecSum-perm s)

-- The two half-plane parts of an edge list.
record Split (E : List Vec) : Set where
  field
    ups los   : List Vec
    ups-upper : All Upper ups
    los-upper : All (λ e → Upper (neg e)) los
    perm      : ups ++ los ↭ dropZero E

split : ∀ E → Split E
split [] = record { ups = [] ; los = [] ; ups-upper = [] ; los-upper = [] ; perm = refl }
split (e ∷ E) with split E | isZero e
... | S | yes z = record { ups = ups ; los = los ; ups-upper = ups-upper ; los-upper = los-upper
                         ; perm = trans perm (↭-reflexive (sym (dz-yes e E z))) }
  where open Split S
... | S | no nz with classify e
...   | inj₁ ue = record { ups = e ∷ ups ; los = los ; ups-upper = ue ∷ ups-upper ; los-upper = los-upper
                         ; perm = trans (prep e perm) (↭-reflexive (sym (dz-no e E nz))) }
  where open Split S
...   | inj₂ (inj₁ un) = record { ups = ups ; los = e ∷ los ; ups-upper = ups-upper ; los-upper = un ∷ los-upper
                         ; perm = trans (shift e ups los) (trans (prep e perm) (↭-reflexive (sym (dz-no e E nz)))) }
  where open Split S
...   | inj₂ (inj₂ z) = ⊥-elim (nz z)

private
  edges-perm : ∀ (S : List Vec) (T : List Vec) {E} → S ++ T ↭ E → merge S [] ++ merge T [] ↭ E
  edges-perm S T r = trans (++⁺ (merge-perm S []) (merge-perm T []))
    (trans (++⁺ (↭-reflexive (++-identityʳ S)) (↭-reflexive (++-identityʳ T))) r)

-- Theorem. A closed edge list is, up to permutation and zero edges, the edge
-- list of a polygon.
sort-polygon : ∀ E → sumV E ≡ (0ℚ , 0ℚ) → ∃ λ Q → edges Q ↭ dropZero E
sort-polygon E h = record
  { up = merge ups [] ; lo = merge los []
  ; up-upper = merge-all ups-upper []
  ; up-sorted = merge-sorted sorted-trans ups-upper [] []
  ; lo-upper = merge-all los-upper []
  ; lo-sorted = merge-sorted lo-trans los-upper [] []
  ; closed = ≡-trans (vecSum-perm (edges-perm ups los perm))
      (≡-trans (vecSum≡sumV (dropZero E)) (≡-trans (dropZero-sumV E) h))
  } , edges-perm ups los perm
  where open Split (split E)
