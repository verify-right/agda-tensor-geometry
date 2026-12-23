{-# OPTIONS --safe --without-K #-}
-- Pointwise width identity for rational polygons.
--
-- For an angle-sorted polygon P walked from a base vertex p, let
-- h P p u be the maximum of ⟨u,q⟩ over the vertices q (a finite-list
-- maximum; this is the support function of the vertex set, hence of the hull).
--
-- Theorem `width-identity`. For every direction u (no unit-length assumption),
--
--   h(u) + h(−u) = ½ Σᵢ |⟨u,eᵢ⟩|.
--
-- Scope. This is the statement already contained in
-- Arithmetic.ProjectionChain.projection-width-twice (2·(max − min) = Σ|gᵢ|)
-- and, for the positive-part form, Arithmetic.PolygonSupport.width-posSum
-- and zonogon-attained. The module adds only the identification of the
-- finite-list maximum h with maxProj and of h(−u) with −minProj.
-- Convention: the closed edge list of a segment [0,e] is (e, −e), so
-- Σ|⟨u,eᵢ⟩| = 2|⟨u,e⟩| and h(u) + h(−u) = |⟨u,e⟩|, the width of the segment.
module Arithmetic.PolygonWidthIdentity where

open import Arithmetic.ChainSpread using (absSum)
open import Arithmetic.ProjectionChain
open import Data.List.Base using (List; []; _∷_; map; foldr)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
import Data.List.Relation.Unary.All as All
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂; ∃)
open import Data.Rational.Base using (ℚ; _+_; _-_; _*_; -_; _≤_; _⊔_; _/_)
import Data.Rational.Properties as Q
open import Data.Rational.Tactic.RingSolver using (solve-∀)
open import Data.Integer.Base using (+_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂)

-- Finite-list maximum of ⟨u,·⟩ over the vertices of the walk from p.
hmax : Vec → Vec → List Vec → ℚ
hmax u p qs = foldr (λ q m → dot u q ⊔ m) (dot u p) qs

h : Polygon → Vec → Vec → ℚ
h P p u = hmax u p (vertices p (edges P))

½ : ℚ
½ = (+ 1) / 2

private
  hmax-ub : ∀ u p {qs q} → q ∈ qs → dot u q ≤ hmax u p qs
  hmax-ub u p {q ∷ qs} (here refl) = Q.p≤p⊔q (dot u q) _
  hmax-ub u p {q ∷ qs} (there m)   = Q.≤-trans (hmax-ub u p m) (Q.p≤q⊔p (dot u q) _)

  hmax-lub : ∀ u p {qs M} → dot u p ≤ M → All (λ q → dot u q ≤ M) qs → hmax u p qs ≤ M
  hmax-lub u p p≤M []         = p≤M
  hmax-lub u p p≤M (q≤ ∷ qs≤) = Q.⊔-lub q≤ (hmax-lub u p p≤M qs≤)

  head-mem : ∀ p es → p ∈ vertices p es
  head-mem p []       = here refl
  head-mem p (_ ∷ es) = here refl

  dot-neg : ∀ u q → dot (neg u) q ≡ - dot u q
  dot-neg (u₁ , u₂) (q₁ , q₂) = lem u₁ u₂ q₁ q₂
    where
    lem : ∀ u₁ u₂ q₁ q₂ → (- u₁) * q₁ + (- u₂) * q₂ ≡ - (u₁ * q₁ + u₂ * q₂)
    lem = solve-∀

-- A value that bounds ⟨u,·⟩ on the vertices and is attained there is h.
h-char : ∀ P p u {M} → All (λ q → dot u q ≤ M) (vertices p (edges P)) →
  (∃ λ q → q ∈ vertices p (edges P) × dot u q ≡ M) → h P p u ≡ M
h-char P p u {M} bd (q , q∈ , eq) = Q.≤-antisym
  (hmax-lub u p (All.lookup bd (head-mem p (edges P))) bd)
  (Q.≤-trans (Q.≤-reflexive (sym eq)) (hmax-ub u p q∈))

h≡maxProj : ∀ P p u → h P p u ≡ maxProj P u p
h≡maxProj P p u = h-char P p u (maxProj-bound P u p) (maxProj-attained P u p)

-- h(−u) = −min ⟨u,·⟩.
h-neg≡-minProj : ∀ P p u → h P p (neg u) ≡ - minProj P u p
h-neg≡-minProj P p u = h-char P p (neg u)
  (All.map (λ {q} mn → Q.≤-trans (Q.≤-reflexive (dot-neg u q)) (Q.neg-antimono-≤ mn)) (minProj-bound P u p))
  (let q , q∈ , eq = minProj-attained P u p
   in q , q∈ , trans (dot-neg u q) (cong -_ eq))

-- Theorem. 2 (h(u) + h(−u)) = Σ |⟨u,eᵢ⟩|.
width-identity-twice : ∀ P p u →
  (h P p u + h P p (neg u)) + (h P p u + h P p (neg u)) ≡ absSum (map (dot u) (edges P))
width-identity-twice P p u =
  trans (cong₂ (λ a b → (a + b) + (a + b)) (h≡maxProj P p u) (h-neg≡-minProj P p u))
    (trans (lem (maxProj P u p) (minProj P u p)) (projection-width-twice P u p))
  where
  lem : ∀ a b → (a + - b) + (a + - b) ≡ (a - b) + (a - b)
  lem = solve-∀

-- Theorem (G7). h(u) + h(−u) = ½ Σ |⟨u,eᵢ⟩|.
width-identity : ∀ P p u →
  h P p u + h P p (neg u) ≡ ½ * absSum (map (dot u) (edges P))
width-identity P p u =
  trans (sym (lem x)) (cong (½ *_) (width-identity-twice P p u))
  where
  x = h P p u + h P p (neg u)
  lem : ∀ x → ½ * (x + x) ≡ x
  lem = solve-∀
