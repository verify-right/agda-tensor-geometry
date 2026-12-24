{-# OPTIONS --safe --without-K #-}
-- First entry of an edge walk into the half-plane ⟨u,·⟩ ≥ c.
--
-- Dual of Arithmetic.ClipExit. Walk from p with ⟨u,p⟩ < c. Either every
-- vertex stays below c (`stays-below`), or there is a first edge ed with
-- ⟨u,q⟩ < c ≤ ⟨u,q + ed⟩, and the edge splits as ed = s·ed + (1−s)·ed with
-- 0 ≤ s ≤ 1 and ⟨u, q + s·ed⟩ = c.
module Arithmetic.ClipEntry where

open import Arithmetic.ClipExit using (sub-nonNeg; Walk; ratio; dot-add; dot-scale; split-edge)
open import Arithmetic.WalkChange using (Change; stays; changes; module FirstChange; first-change)
open import Arithmetic.ConvexSplit using (Point; add; scale)
open import Arithmetic.ProjectionChain using (Vec; dot; vertices)
open import Data.List.Base using (List; []; _∷_; _++_; map)
open import Data.List.Relation.Unary.All using (All)
open import Data.List.Relation.Unary.All.Properties using (map⁺)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Data.Rational.Base using (ℚ; 0ℚ; 1ℚ; _+_; _-_; _*_; -_; _≤_; _<_)
import Data.Rational.Properties as Q
open import Data.Rational.Tactic.RingSolver using (solve-∀)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst)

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
first-entry u c p E h = from (first-change (λ x → dot u x Q.<? c) p E h)
  where
  from : Change (λ x → dot u x < c) p E → Entry u c p E
  from (stays all) = stays-below (map⁺ all)
  from (changes X) = enters record
    { E₁ = E₁ ; E₃ = E₃ ; ed = ed ; q = q ; s = 1ℚ - t ; walk = walk ; split = split ; before = map⁺ before
    ; outside = holds ; inside = c≤ ; s≥0 = sub-nonNeg (proj₁ (proj₂ (proj₂ R)))
    ; s≤1 = Q.+-monoʳ-≤ 1ℚ (Q.neg-antimono-≤ (proj₁ (proj₂ R))) ; on-line = line ; pieces = split-edge (1ℚ - t) ed }
    where
    open FirstChange X
    c≤ = Q.≮⇒≥ fails
    R = ratio (dot u (add q ed)) (dot u q) c c≤ holds
    t = proj₁ R
    gd : dot u ed ≡ dot u (add q ed) - dot u q
    gd = g-eq (dot u q) (dot u ed) (dot u (add q ed)) (dot-add u q ed)
    line : dot u (add q (scale (1ℚ - t) ed)) ≡ c
    line = trans (dot-add u q (scale (1ℚ - t) ed)) (trans (cong (dot u q +_) (dot-scale u (1ℚ - t) ed))
      (trans (cong (λ g → dot u q + (1ℚ - t) * g) gd)
        (line-lem (dot u (add q ed)) (dot u q) t c (proj₂ (proj₂ (proj₂ R))))))
