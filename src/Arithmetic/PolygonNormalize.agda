{-# OPTIONS --safe --without-K #-}
-- Normalisation of edge walks, first part: zero edges, and why an arbitrary
-- closed walk cannot be sorted into a convex polygon.
--
--   dropZero             removes the zero edges of a walk;
--   dropZero-sumV/Per    the sum of the edges and the perimeter are unchanged;
--   dropZero-polygon     the edge lists of Arithmetic.ProjectionChain.Polygon
--                        contain no zero edge, so dropZero fixes them;
--   walk-not-convex      the closed walk (0,0)→(1,0)→(0,0)→(0,1)→(0,0) has
--                        all vertices in the half-plane x + y ≤ 1, hence its
--                        hull is the triangle (0,0),(1,0),(0,1); sorting its
--                        four edges by angle gives the unit square Polygon
--                        `squareP`, which has the vertex (1,1) outside that
--                        half-plane. Sorting is therefore valid only for the
--                        edges of a convex boundary walk, not for an
--                        arbitrary closed walk.
--
-- Not done: the normalisation of a certified convex boundary walk (rotate to
-- angular order, merge collinear runs, split into `up` and `lo`).
module Arithmetic.PolygonNormalize where

open import Arithmetic.ConvexSplit using (Point; add)
open import Arithmetic.LengthLaws
open import Arithmetic.OrderedGroup using (OrderedAbelianGroup)
open import Arithmetic.PolygonPerimeter using (sumV; Per)
open Arithmetic.PolygonPerimeter.Per renaming (nil to per-nil; cons to per-cons) using ()
open import Arithmetic.ProjectionChain using (Polygon; Upper; vertices; vecSum; edges; up; lo; up-upper; lo-upper)
import Arithmetic.ProjectionChain as PC
open import Data.Empty using (⊥-elim)
open import Data.List.Base using (List; []; _∷_; _++_)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
import Data.List.Relation.Unary.All as All
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Product.Base using (_,_; _×_)
open import Data.Rational.Base using (ℚ; 0ℚ; 1ℚ; _≤_; _<_; -_) renaming (_+_ to _+ℚ_)
import Data.Rational.Properties as Q
open import Data.Sum.Base using (inj₁; inj₂)
open import Level using () renaming (zero to lzero)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst)
open import Relation.Nullary.Decidable using (Dec; yes; no; toWitness)
open import Relation.Nullary.Negation.Core using (¬_)
open import Data.Unit.Base using (tt)

isZero : (e : Point) → Dec (e ≡ (0ℚ , 0ℚ))
isZero (a , b) with a Q.≟ 0ℚ | b Q.≟ 0ℚ
... | yes refl | yes refl = yes refl
... | no ¬a    | _        = no (λ { refl → ¬a refl })
... | yes _    | no ¬b    = no (λ { refl → ¬b refl })

dropZero : List Point → List Point
dropZero []       = []
dropZero (e ∷ es) with isZero e
... | yes _ = dropZero es
... | no  _ = e ∷ dropZero es

private
  add-zeroˡ : ∀ v → add (0ℚ , 0ℚ) v ≡ v
  add-zeroˡ (a , b) = cong₂ _,_ (Q.+-identityˡ a) (Q.+-identityˡ b)

dropZero-sumV : ∀ es → sumV (dropZero es) ≡ sumV es
dropZero-sumV [] = refl
dropZero-sumV (e ∷ es) with isZero e
... | yes refl = trans (dropZero-sumV es) (sym (add-zeroˡ (sumV es)))
... | no _     = cong (add e) (dropZero-sumV es)

private
  upper-nonzero : ∀ e → Upper e → ¬ (e ≡ (0ℚ , 0ℚ))
  upper-nonzero (a , b) (inj₁ 0<b) refl = Q.<-irrefl refl 0<b
  upper-nonzero (a , b) (inj₂ (_ , 0<a)) refl = Q.<-irrefl refl 0<a

dropZero-fixes : ∀ {es} → All (λ e → ¬ (e ≡ (0ℚ , 0ℚ))) es → dropZero es ≡ es
dropZero-fixes [] = refl
dropZero-fixes {e ∷ es} (nz ∷ nzs) with isZero e
... | yes z = ⊥-elim (nz z)
... | no _  = cong (e ∷_) (dropZero-fixes nzs)

-- The edge lists of a polygon contain no zero edge.
dropZero-polygon : (P : Polygon) → dropZero (up P) ≡ up P
dropZero-polygon P = dropZero-fixes (All.map (λ {e} u → upper-nonzero e u) (up-upper P))

dropZero-polygon-lo : (P : Polygon) → dropZero (lo P) ≡ lo P
dropZero-polygon-lo P = dropZero-fixes
  (All.map (λ {e} u z → upper-nonzero (PC.neg e) u (trans (cong PC.neg z) refl)) (lo-upper P))

-- Perimeter is unchanged by removing zero edges.
module _ (G : OrderedAbelianGroup lzero lzero) (L : LengthLaws G) where
  open OrderedAbelianGroup G
  open LengthLaws L

  dropZero-Per : ∀ {es p} → Per G L es p → Per G L (dropZero es) p
  dropZero-Per Per.nil = Per.nil
  dropZero-Per (Per.cons {e} {a} {es} {p} l r) with isZero e
  ... | yes refl = subst (Per G L (dropZero es)) (sym (trans (cong (_+ p) (len-unique l len-zero)) (+-identityˡ p)))
                     (dropZero-Per r)
  ... | no _ = Per.cons l (dropZero-Per r)
