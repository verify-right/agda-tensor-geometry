{-# OPTIONS --safe --without-K #-}
-- The Λ-width of a hull polygon is at most q (half (Σ_edges fr ℓ)).
--
-- In an ordered domain K with embedding ι and reciprocal Rc, let q = divMap Rc be the division
-- map of Arithmetic.PrimeVecInverseDivMap, and ℓ e the length of an edge e in K. The width of
-- a polygon is half its perimeter (Arithmetic.PolygonWidth): wL = ι ½ · Σ_edges ℓ e.
--
-- Theorem `q-half-per`. q (half (Σ_edges fr (ℓ e))) ≡ ι ½ · Σ_edges ℓ e, since q is additive
-- (q-⊞), q (fr a) = a, and half is additive on Frac (HullWidthGlue.half-Hom).
-- Hence the hypothesis wL ≤ q (half (Σ fr ℓ)) of Arithmetic.HullDominance.hull-dominance-Lam
-- holds, with equality, for wL = ι ½ · Σ ℓ. It cannot hold for an arbitrary wL in K:
-- wL is a free variable there, so the bound constrains it only through its definition.
module Arithmetic.HullWidthLam where

import Arithmetic.CroftonPrice as CP
import Arithmetic.CroftonThreeSitePrice as T3
import Arithmetic.HullWidthGlue as HG
open import Arithmetic.OrderedDomain using (OrderedDomain; module Lemmas)
open import Arithmetic.OrderedDomainLength using (Embedding)
open import Arithmetic.OrderedDomainInverse using (Inverse)
import Arithmetic.PrimeVecInverseDivMap as ID
import Arithmetic.PrimeVecWeightEv as W
open import Data.Integer.Base using (+_)
open import Data.List.Base using (List; []; _∷_)
import Data.Rational.Base as ℚ
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂)

module _ (K : OrderedDomain) (E : Embedding K) (Rc : Inverse K) where
  open OrderedDomain K using (Carrier; 0#; 1#; _+_; _*_)
  open Lemmas K
  open S using (solve; _:+_; _:*_; :-_; _:=_; con)
  open Embedding E using (ι; ι-1; ι-+)
  open Inverse Rc
  open W.DivMap (ID.divMap K E Rc) using (q; q-cong; q-⊞; q-0)
  private
    fr = CP.fr K E
    half = T3.half K E
    _⊞_ = CP._⊞_ K E
    sumL = HG.sumL K E
    HH = HG.half-Hom K E

  -- the perimeter of a list of edges
  per : ∀ {X : Set} → (X → Carrier) → List X → Carrier
  per ℓ []       = 0#
  per ℓ (e ∷ es) = ℓ e + per ℓ es

  q-fr : ∀ a → q (fr a) ≡ a
  q-fr a = trans (cong (a *_) i1) (solve 1 (λ a → a :* con (+ 1) := a) refl a)
    where
    i1 : inv 1# _ ≡ 1#
    i1 = trans (sym (solve 1 (λ a → con (+ 1) :* a := a) refl (inv 1# _))) (inv-r 1# _)

  private
    ½ = ι ℚ.½
    ½+½ : ½ + ½ ≡ 1#
    ½+½ = trans (sym (ι-+ ℚ.½ ℚ.½)) (trans (cong ι (refl {x = ℚ.1ℚ})) ι-1)

  q-half-fr : ∀ a → q (half (fr a)) ≡ ½ * a
  q-half-fr a = trans (sym (q-cong (T3.half-of K E Q (fr a) QQ))) (q-fr (½ * a))
    where
    Q = fr (½ * a)
    e : ∀ h a → ((h * a) * 1# + (h * a) * 1#) * 1# ≡ (h + h) * a
    e = solve 2 (λ h a → ((h :* a) :* con (+ 1) :+ (h :* a) :* con (+ 1)) :* con (+ 1) := (h :+ h) :* a) refl
    QQ : CP._≈_ K E (Q ⊞ Q) (fr a)
    QQ = trans (e ½ a) (trans (cong (_* a) ½+½) (trans (solve 1 (λ a → con (+ 1) :* a := a :* (con (+ 1) :* con (+ 1))) refl a) refl))

  -- q (half Σ fr ℓ) is half the perimeter
  q-half-per : ∀ {X : Set} (ℓ : X → Carrier) es → q (half (sumL (λ e → fr (ℓ e)) es)) ≡ ½ * per ℓ es
  q-half-per ℓ [] = trans (q-cong (HG.Hom.zero HH)) (trans q-0 (sym (solve 1 (λ h → h :* con (+ 0) := con (+ 0)) refl ½)))
  q-half-per ℓ (e ∷ es) =
    trans (q-cong (CP.≈-sym K E {half (fr (ℓ e)) ⊞ half (sumL (λ x → fr (ℓ x)) es)} {half (fr (ℓ e) ⊞ sumL (λ x → fr (ℓ x)) es)} (HG.Hom.add HH (fr (ℓ e)) (sumL (λ x → fr (ℓ x)) es))))
      (trans (q-⊞ (half (fr (ℓ e))) (half (sumL (λ x → fr (ℓ x)) es)))
        (trans (cong₂ _+_ (q-half-fr (ℓ e)) (q-half-per ℓ es))
          (sym (solve 3 (λ h a p → h :* (a :+ p) := h :* a :+ h :* p) refl ½ (ℓ e) (per ℓ es)))))
