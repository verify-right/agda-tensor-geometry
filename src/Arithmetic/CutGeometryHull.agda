{-# OPTIONS --safe --without-K #-}
-- Interval facts for projected convex sets, used to build the endpoint
-- witnesses of Arithmetic.CutGeometryWidth.
--
-- Eto, The Integers We Thought We Knew, Theorem A.6(c) and Corollary A.4(c):
-- https://hexagonmath.org/pdf/2612.04265v1#page=44
--
--   intermediate     if H is convex, p, q ∈ H and π p ≤ t ≤ π q, then t is
--                    a value of π on H (blend with weights π q − t and
--                    t − π p);
--   hull-bounds      if π lies in [lo, hi] on the generators V, it does so
--                    on Hull V;
--   upper-convex, lower-convex
--                    the closed halves of a convex set are convex;
--   endpoints-upper, endpoints-lower
--                    a piece lying in the strip [ι a, ι b] of π and
--                    containing points with π-values ι a and ι b has
--                    exactly the π-values [ι a, ι b].
--
-- The extremal points of a piece of a hull are in general crossing points
-- of the cut line, not generators; they are arguments here.
module Arithmetic.CutGeometryHull where

open import Arithmetic.ConvexSplit using (Point; Split; split; module Blend)
open import Arithmetic.ProjectionBlend using (AffineForm; module Projection)
open import Arithmetic.CutGeometry
open import Arithmetic.CutGeometryWidth using (Endpoints)
open import Arithmetic.IntegerRational using (ι)
open import Data.Integer.Base using (ℤ)
open import Data.Rational.Base using (ℚ; 0ℚ; _+_; _-_; _*_; _≤_; _<_; -_; positive; nonNegative)
import Data.Rational.Properties as Q
open import Data.Rational.Tactic.RingSolver using (solve-∀)
open import Data.Product.Base using (_×_; _,_; ∃)
open import Relation.Binary.Definitions using (tri<; tri≈; tri>)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong; trans; sym; subst; cong₂)
open import Data.Empty using (⊥-elim)

private
  diff≥0 : ∀ {x y} → x ≤ y → 0ℚ ≤ y - x
  diff≥0 {x} {y} x≤y = Q.≤-trans (Q.≤-reflexive (sym (Q.+-inverseʳ x)))
    (Q.+-monoˡ-≤ (- x) x≤y)

  diff>0 : ∀ {x y} → x < y → 0ℚ < y - x
  diff>0 {x} {y} x<y = subst (_< y - x) (Q.+-inverseʳ x)
    (Q.+-mono-<-≤ x<y (Q.≤-refl {x = - x}))

  sum-diffs : ∀ x y t → (y - t) + (t - x) ≡ y - x
  sum-diffs = solve-∀

  weighted : ∀ x y t → (y - t) * x + (t - x) * y ≡ (y - x) * t
  weighted = solve-∀

  regroup : ∀ d u v x y → d * (u * x + v * y) ≡ (d * u) * x + (d * v) * y
  regroup = solve-∀

module _ (π : AffineForm) {H : Point → Set} (conv : Convex H) where
  private eπ = AffineForm.eval π

  -- Intermediate value theorem for a segment inside H.
  intermediate : ∀ {p q t} → H p → H q → eπ p ≤ t → t ≤ eπ q → Values π H t
  intermediate {p} {q} {t} Hp Hq p≤t t≤q with Q.<-cmp (eπ p) (eπ q)
  ... | tri> _ _ q<p = ⊥-elim (Q.≤⇒≯ (Q.≤-trans p≤t t≤q) q<p)
  ... | tri≈ _ pq _ =
        p , Hp , sym (Q.≤-antisym (Q.≤-trans t≤q (Q.≤-reflexive (sym pq))) p≤t)
  ... | tri< p<q _ _ = Blend.mix s p q , conv s Hp Hq , value
    where
    s : Split (eπ q - t) (t - eπ p)
    s = split _ _ (diff≥0 t≤q) (diff≥0 p≤t)
    open Split s
    d : ℚ
    d = eπ q - eπ p
    instance d-pos = positive (diff>0 p<q)
    m = eπ (Blend.mix s p q)
    D : ℚ
    D = (eπ q - t) + (t - eπ p)
    combined : d * m ≡ d * t
    combined =
      trans (cong (_* m) (sym (sum-diffs (eπ p) (eπ q) t)))
      (trans (cong (D *_) (Projection.commute s π p q))
      (trans (regroup D u v (eπ p) (eπ q))
      (trans (cong₂ (λ x y → x * eπ p + y * eπ q) left-mass right-mass)
             (weighted (eπ p) (eπ q) t))))
    value : m ≡ t
    value = Q.≤-antisym
      (Q.*-cancelˡ-≤-pos d (Q.≤-reflexive combined))
      (Q.*-cancelˡ-≤-pos d (Q.≤-reflexive (sym combined)))
