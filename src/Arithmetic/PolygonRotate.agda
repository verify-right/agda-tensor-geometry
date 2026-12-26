{-# OPTIONS --safe --without-K #-}
-- Vertex sets of edge walks: rotation of a closed walk and removal of zero
-- edges leave the set of vertices (hence the hull) unchanged.
--
--   vertices-split/join  x lies on the walk c ++ d from p iff it lies on the
--                        walk c from p or on d from p + Σc;
--   rotate-closed        for a closed walk c ++ d (Σ(c ++ d) = 0), the walk
--                        d ++ c from p + Σc has the same vertices;
--   dropZero-vertices    removing zero edges does not change the vertices;
--   normalise-hull       a closed walk whose zero-free form is a rotation of
--                        the edge list of a polygon P has its vertices among
--                        those of P;
--   normalise-hull⁻      conversely, the vertices of P (from the shifted start)
--                        are vertices of the walk.
--
-- This is the hull-preserving part of normalising a convex boundary walk. The
-- certificate that the rotated list is in angular order is the hypothesis
-- `d ++ c ≡ edges P`; computing the rotation from a cyclic order test is not
-- done here.
module Arithmetic.PolygonRotate where

open import Arithmetic.PointGroup using (add-assoc; add-comm; add-identityʳ)
open import Arithmetic.ConvexSplit using (add)
open import Arithmetic.PolygonNormalize using (isZero; dropZero; dropZero-sumV)
open import Arithmetic.PolygonPerimeter using (sumV; sumV-++)
open import Arithmetic.ProjectionChain using (Vec; vertices; Polygon; edges)
open import Arithmetic.WalkVertices public using (vertices-split; vertices-join₁; vertices-join₂)
open import Data.List.Base using (List; []; _∷_; _++_)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Product.Base using (_,_; proj₁; proj₂)
open import Data.Rational.Base using (ℚ; 0ℚ; 1ℚ; _+_)
import Data.Rational.Properties as Q
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst)
open import Relation.Nullary.Decidable using (yes; no)

-- Two steps that sum to zero return to the start.
return : ∀ p u v → add u v ≡ (0ℚ , 0ℚ) → add (add p u) v ≡ p
return p u v h = trans (add-assoc p u v) (trans (cong (add p) h) (add-identityʳ p))

-- Rotating a closed walk keeps its vertices.
rotate-closed : ∀ p c d → sumV (c ++ d) ≡ (0ℚ , 0ℚ) → ∀ {x} →
  x ∈ vertices p (c ++ d) → x ∈ vertices (add p (sumV c)) (d ++ c)
rotate-closed p c d cl m with vertices-split p c d m
... | inj₂ m′ = vertices-join₁ _ d c m′
... | inj₁ m′ = vertices-join₂ _ d c (subst (λ q → _ ∈ vertices q c) (sym back) m′)
  where
  back : add (add p (sumV c)) (sumV d) ≡ p
  back = return p (sumV c) (sumV d) (trans (sym (sumV-++ c d)) cl)

-- Removing zero edges keeps the vertices.
dropZero-vertices : ∀ p es {x} → x ∈ vertices p es → x ∈ vertices p (dropZero es)
dropZero-vertices p [] m = m
dropZero-vertices p (e ∷ es) m with isZero e
dropZero-vertices p (e ∷ es) (here eq) | yes _ = vertices-join₁ p [] (dropZero es) (here eq)
dropZero-vertices p (e ∷ es) (there m) | yes refl =
  dropZero-vertices p es (subst (λ q → _ ∈ vertices q es) (add-identityʳ p) m)
dropZero-vertices p (e ∷ es) (here eq) | no _ = here eq
dropZero-vertices p (e ∷ es) (there m) | no _ = there (dropZero-vertices (add p e) es m)

-- A closed walk whose zero-free form rotates to the edges of a polygon P has
-- its vertices among those of P, with the start shifted by Σc.
normalise-hull : ∀ p es c d (P : Polygon) → sumV es ≡ (0ℚ , 0ℚ) →
  dropZero es ≡ c ++ d → d ++ c ≡ edges P → ∀ {x} →
  x ∈ vertices p es → x ∈ vertices (add p (sumV c)) (edges P)
normalise-hull p es c d P cl dz rot m =
  subst (λ l → _ ∈ vertices (add p (sumV c)) l) rot
    (rotate-closed p c d cl′ (subst (λ l → _ ∈ vertices p l) dz (dropZero-vertices p es m)))
  where
  cl′ : sumV (c ++ d) ≡ (0ℚ , 0ℚ)
  cl′ = trans (cong sumV (sym dz)) (trans (dropZero-sumV es) cl)

-- Zero edges add no vertices.
dropZero-vertices⁻ : ∀ p es {x} → x ∈ vertices p (dropZero es) → x ∈ vertices p es
dropZero-vertices⁻ p [] m = m
dropZero-vertices⁻ p (e ∷ es) m with isZero e
dropZero-vertices⁻ p (e ∷ es) m | yes refl =
  there (subst (λ q → _ ∈ vertices q es) (sym (add-identityʳ p)) (dropZero-vertices⁻ p es m))
dropZero-vertices⁻ p (e ∷ es) (here eq) | no _ = here eq
dropZero-vertices⁻ p (e ∷ es) (there m) | no _ = there (dropZero-vertices⁻ (add p e) es m)

-- Converse of `normalise-hull`.
normalise-hull⁻ : ∀ p es c d (P : Polygon) → sumV es ≡ (0ℚ , 0ℚ) →
  dropZero es ≡ c ++ d → d ++ c ≡ edges P → ∀ {x} →
  x ∈ vertices (add p (sumV c)) (edges P) → x ∈ vertices p es
normalise-hull⁻ p es c d P cl dz rot {x} m =
  dropZero-vertices⁻ p es (subst (λ l → x ∈ vertices p l) (sym dz) (subst (λ q → x ∈ vertices q (c ++ d)) back m₂))
  where
  cl′ : sumV (c ++ d) ≡ (0ℚ , 0ℚ)
  cl′ = trans (cong sumV (sym dz)) (trans (dropZero-sumV es) cl)
  cl″ : sumV (d ++ c) ≡ (0ℚ , 0ℚ)
  cl″ = trans (sumV-++ d c) (trans (add-comm (sumV d) (sumV c)) (trans (sym (sumV-++ c d)) cl′))
  m₁ : x ∈ vertices (add p (sumV c)) (d ++ c)
  m₁ = subst (λ l → x ∈ vertices (add p (sumV c)) l) (sym rot) m
  m₂ : x ∈ vertices (add (add p (sumV c)) (sumV d)) (c ++ d)
  m₂ = rotate-closed (add p (sumV c)) d c cl″ m₁
  back : add (add p (sumV c)) (sumV d) ≡ p
  back = return p (sumV c) (sumV d) (trans (sym (sumV-++ c d)) cl′)
