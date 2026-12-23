{-# OPTIONS --safe --without-K #-}
-- First entry of an edge walk into the half-plane ⟨u,·⟩ ≥ c.
--
-- Dual of Arithmetic.ClipExit. Walk from p with ⟨u,p⟩ < c. Either every
-- vertex stays below c (`stays-below`), or there is a first edge ed with
-- ⟨u,q⟩ < c ≤ ⟨u,q + ed⟩, and the edge splits as ed = s·ed + (1−s)·ed with
-- 0 ≤ s ≤ 1 and ⟨u, q + s·ed⟩ = c.
module Arithmetic.ClipEntry where

open import Arithmetic.ClipExit using (sub-nonNeg; Walk; nil; cons; ratio; dot-add; dot-scale; split-edge)
open import Arithmetic.ConvexSplit using (Point; add; scale)
open import Arithmetic.ProjectionChain using (Vec; dot; vertices)
open import Data.List.Base using (List; []; _∷_; _++_; map)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Data.Rational.Base using (ℚ; 0ℚ; 1ℚ; _+_; _-_; _*_; -_; _≤_; _<_)
import Data.Rational.Properties as Q
open import Data.Rational.Tactic.RingSolver using (solve-∀)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst)
open import Relation.Nullary.Decidable using (yes; no)

record Entering (u : Vec) (c : ℚ) (p : Point) (E : List Vec) : Set where
  field
    E₁ E₃ : List Vec
    ed q  : Vec
    s     : ℚ
    walk    : Walk p E₁ q
    split   : E ≡ E₁ ++ ed ∷ E₃
    before  : All (_< c) (map (dot u) (vertices p E₁))
    outside : dot u q < c
    inside  : c ≤ dot u (add q ed)
    s≥0     : 0ℚ ≤ s
    s≤1     : s ≤ 1ℚ
    on-line : dot u (add q (scale s ed)) ≡ c
    pieces  : add (scale s ed) (scale (1ℚ - s) ed) ≡ ed

data Entry (u : Vec) (c : ℚ) (p : Point) (E : List Vec) : Set where
  stays-below : All (_< c) (map (dot u) (vertices p E)) → Entry u c p E
  enters      : Entering u c p E → Entry u c p E

private
  prepend : ∀ u c p es e → dot u p < c → Entering u c (add p e) es → Entering u c p (e ∷ es)
  prepend u c p es e p<c X = record
    { E₁ = e ∷ E₁ ; E₃ = E₃ ; ed = ed ; q = q ; s = s
    ; walk = cons walk ; split = cong (e ∷_) split
    ; before = p<c ∷ before ; outside = outside ; inside = inside
    ; s≥0 = s≥0 ; s≤1 = s≤1 ; on-line = on-line ; pieces = pieces }
    where open Entering X

  g-eq : ∀ y g x → x ≡ y + g → g ≡ x - y
  g-eq y g x refl = lem y g
    where
    lem : ∀ y g → g ≡ (y + g) - y
    lem = solve-∀

  line-lem : ∀ x y t c → t * (x - y) ≡ x - c → y + (1ℚ - t) * (x - y) ≡ c
  line-lem x y t c h = trans (lem₁ x y t) (trans (cong (λ z → x - z) h) (lem₂ x c))
    where
    lem₁ : ∀ x y t → y + (1ℚ - t) * (x - y) ≡ x - t * (x - y)
    lem₁ = solve-∀
    lem₂ : ∀ x c → x - (x - c) ≡ c
    lem₂ = solve-∀

first-entry : ∀ u c p E → dot u p < c → Entry u c p E
first-entry u c p [] p<c = stays-below (p<c ∷ [])
first-entry u c p (e ∷ es) p<c with c Q.≤? dot u (add p e)
... | no ¬c≤ = step (first-entry u c (add p e) es (Q.≰⇒> ¬c≤))
  where
  step : Entry u c (add p e) es → Entry u c p (e ∷ es)
  step (stays-below all) = stays-below (p<c ∷ all)
  step (enters X) = enters (prepend u c p es e p<c X)
... | yes c≤ = enters record
    { E₁ = [] ; E₃ = es ; ed = e ; q = p ; s = 1ℚ - t
    ; walk = nil ; split = refl ; before = p<c ∷ [] ; outside = p<c ; inside = c≤
    ; s≥0 = sub-nonNeg (proj₁ (proj₂ (proj₂ R)))
    ; s≤1 = ≤1 (proj₁ (proj₂ R))
    ; on-line = line ; pieces = split-edge (1ℚ - t) e }
  where
  R = ratio (dot u (add p e)) (dot u p) c c≤ p<c
  t = proj₁ R
  eq = proj₂ (proj₂ (proj₂ R))
  ≤1 : 0ℚ ≤ t → 1ℚ - t ≤ 1ℚ
  ≤1 0≤t = Q.≤-trans (Q.+-monoʳ-≤ 1ℚ (Q.neg-antimono-≤ 0≤t)) (Q.≤-reflexive refl)
  gd : dot u e ≡ dot u (add p e) - dot u p
  gd = g-eq (dot u p) (dot u e) (dot u (add p e)) (dot-add u p e)
  line : dot u (add p (scale (1ℚ - t) e)) ≡ c
  line = trans (dot-add u p (scale (1ℚ - t) e))
    (trans (cong (dot u p +_) (dot-scale u (1ℚ - t) e))
      (trans (cong (λ g → dot u p + (1ℚ - t) * g) gd)
        (line-lem (dot u (add p e)) (dot u p) t c eq)))
