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

open import Arithmetic.ConvexSplit using (add)
open import Arithmetic.PolygonNormalize using (isZero; dropZero; dropZero-sumV)
open import Arithmetic.PolygonPerimeter using (sumV; sumV-++)
open import Arithmetic.ProjectionChain using (Vec; vertices; Polygon; edges)
open import Data.List.Base using (List; []; _∷_; _++_)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Product.Base using (_,_; proj₁; proj₂)
open import Data.Rational.Base using (ℚ; 0ℚ; 1ℚ; _+_)
import Data.Rational.Properties as Q
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst)
open import Relation.Nullary.Decidable using (yes; no)

private
  _⊞_ : Vec → Vec → Vec
  p ⊞ e = proj₁ p + proj₁ e , proj₂ p + proj₂ e


  ⊞-assoc′ : ∀ p u v → (p ⊞ u) ⊞ v ≡ p ⊞ add u v
  ⊞-assoc′ (a , b) (c , d) (e , f) = cong₂ _,_ (Q.+-assoc a c e) (Q.+-assoc b d f)

  add-comm : ∀ v w → add v w ≡ add w v
  add-comm (a , b) (c , d) = cong₂ _,_ (Q.+-comm a c) (Q.+-comm b d)

  ⊞-zero : ∀ p → p ⊞ (0ℚ , 0ℚ) ≡ p
  ⊞-zero (a , b) = cong₂ _,_ (Q.+-identityʳ a) (Q.+-identityʳ b)

  ⊞-cancel : ∀ p u v → add u v ≡ (0ℚ , 0ℚ) → (p ⊞ u) ⊞ v ≡ p
  ⊞-cancel p u v h = trans (⊞-assoc′ p u v) (trans (cong (p ⊞_) h) (⊞-zero p))

vertices-split : ∀ p c d {x} → x ∈ vertices p (c ++ d) →
  x ∈ vertices p c ⊎ x ∈ vertices (p ⊞ sumV c) d
vertices-split p [] d {x} m = inj₂ (subst (λ q → x ∈ vertices q d) (sym (⊞-zero p)) m)
vertices-split p (e ∷ c) d (here eq) = inj₁ (here eq)
vertices-split p (e ∷ c) d (there m) with vertices-split (p ⊞ e) c d m
... | inj₁ m′ = inj₁ (there m′)
... | inj₂ m′ = inj₂ (subst (λ q → _ ∈ vertices q d) (⊞-assoc′ p e (sumV c)) m′)

vertices-join₁ : ∀ p c d {x} → x ∈ vertices p c → x ∈ vertices p (c ++ d)
vertices-join₁ p [] d {x} (here eq) = vertices-head p d eq
  where
  vertices-head : ∀ p es {x} → x ≡ p → x ∈ vertices p es
  vertices-head p [] eq = here eq
  vertices-head p (e ∷ es) eq = here eq
vertices-join₁ p (e ∷ c) d (here eq) = here eq
vertices-join₁ p (e ∷ c) d (there m) = there (vertices-join₁ (p ⊞ e) c d m)

vertices-join₂ : ∀ p c d {x} → x ∈ vertices (p ⊞ sumV c) d → x ∈ vertices p (c ++ d)
vertices-join₂ p [] d {x} m = subst (λ q → x ∈ vertices q d) (⊞-zero p) m
vertices-join₂ p (e ∷ c) d m = there (vertices-join₂ (p ⊞ e) c d
  (subst (λ q → _ ∈ vertices q d) (sym (⊞-assoc′ p e (sumV c))) m))

-- Rotating a closed walk keeps its vertices.
rotate-closed : ∀ p c d → sumV (c ++ d) ≡ (0ℚ , 0ℚ) → ∀ {x} →
  x ∈ vertices p (c ++ d) → x ∈ vertices (p ⊞ sumV c) (d ++ c)
rotate-closed p c d cl m with vertices-split p c d m
... | inj₂ m′ = vertices-join₁ _ d c m′
... | inj₁ m′ = vertices-join₂ _ d c (subst (λ q → _ ∈ vertices q c) (sym back) m′)
  where
  back : ((p ⊞ sumV c) ⊞ sumV d) ≡ p
  back = ⊞-cancel p (sumV c) (sumV d) (trans (sym (sumV-++ c d)) cl)

-- Removing zero edges keeps the vertices.
dropZero-vertices : ∀ p es {x} → x ∈ vertices p es → x ∈ vertices p (dropZero es)
dropZero-vertices p [] m = m
dropZero-vertices p (e ∷ es) m with isZero e
dropZero-vertices p (e ∷ es) (here eq) | yes _ = vertices-join₁ p [] (dropZero es) (here eq)
dropZero-vertices p (e ∷ es) (there m) | yes refl =
  dropZero-vertices p es (subst (λ q → _ ∈ vertices q es) (⊞-zero p) m)
dropZero-vertices p (e ∷ es) (here eq) | no _ = here eq
dropZero-vertices p (e ∷ es) (there m) | no _ = there (dropZero-vertices (p ⊞ e) es m)

-- A closed walk whose zero-free form rotates to the edges of a polygon P has
-- its vertices among those of P, with the start shifted by Σc.
normalise-hull : ∀ p es c d (P : Polygon) → sumV es ≡ (0ℚ , 0ℚ) →
  dropZero es ≡ c ++ d → d ++ c ≡ edges P → ∀ {x} →
  x ∈ vertices p es → x ∈ vertices (p ⊞ sumV c) (edges P)
normalise-hull p es c d P cl dz rot m =
  subst (λ l → _ ∈ vertices (p ⊞ sumV c) l) rot
    (rotate-closed p c d cl′ (subst (λ l → _ ∈ vertices p l) dz (dropZero-vertices p es m)))
  where
  cl′ : sumV (c ++ d) ≡ (0ℚ , 0ℚ)
  cl′ = trans (cong sumV (sym dz)) (trans (dropZero-sumV es) cl)

-- Zero edges add no vertices.
dropZero-vertices⁻ : ∀ p es {x} → x ∈ vertices p (dropZero es) → x ∈ vertices p es
dropZero-vertices⁻ p [] m = m
dropZero-vertices⁻ p (e ∷ es) m with isZero e
dropZero-vertices⁻ p (e ∷ es) m | yes refl =
  there (subst (λ q → _ ∈ vertices q es) (sym (⊞-zero p)) (dropZero-vertices⁻ p es m))
dropZero-vertices⁻ p (e ∷ es) (here eq) | no _ = here eq
dropZero-vertices⁻ p (e ∷ es) (there m) | no _ = there (dropZero-vertices⁻ (p ⊞ e) es m)

-- Converse of `normalise-hull`.
normalise-hull⁻ : ∀ p es c d (P : Polygon) → sumV es ≡ (0ℚ , 0ℚ) →
  dropZero es ≡ c ++ d → d ++ c ≡ edges P → ∀ {x} →
  x ∈ vertices (p ⊞ sumV c) (edges P) → x ∈ vertices p es
normalise-hull⁻ p es c d P cl dz rot {x} m =
  dropZero-vertices⁻ p es (subst (λ l → x ∈ vertices p l) (sym dz) (subst (λ q → x ∈ vertices q (c ++ d)) back m₂))
  where
  cl′ : sumV (c ++ d) ≡ (0ℚ , 0ℚ)
  cl′ = trans (cong sumV (sym dz)) (trans (dropZero-sumV es) cl)
  cl″ : sumV (d ++ c) ≡ (0ℚ , 0ℚ)
  cl″ = trans (sumV-++ d c) (trans (add-comm (sumV d) (sumV c)) (trans (sym (sumV-++ c d)) cl′))
  m₁ : x ∈ vertices (p ⊞ sumV c) (d ++ c)
  m₁ = subst (λ l → x ∈ vertices (p ⊞ sumV c) l) (sym rot) m
  m₂ : x ∈ vertices ((p ⊞ sumV c) ⊞ sumV d) (c ++ d)
  m₂ = rotate-closed (p ⊞ sumV c) d c cl″ m₁
  back : (p ⊞ sumV c) ⊞ sumV d ≡ p
  back = ⊞-cancel p (sumV c) (sumV d) (trans (sym (sumV-++ c d)) cl′)
