{-# OPTIONS --safe --without-K #-}
-- First exit of an edge walk from a half-plane.
--
-- Let φ = ⟨u,·⟩ − c be an affine form and p a point with φ(p) ≥ 0, i.e.
-- ⟨u,p⟩ ≥ c. Walk from p along the edges E. Either every vertex stays in
-- {⟨u,·⟩ ≥ c} (`stays`), or there is a first edge e = a + b leaving it:
--
--   E = E₁ ++ e ∷ E₃,  the walk E₁ ends at q with ⟨u,q⟩ ≥ c, all earlier
--   vertices have ⟨u,·⟩ ≥ c, ⟨u,q + e⟩ < c, and a = t·e, b = (1−t)·e with
--   0 ≤ t ≤ 1 and ⟨u, q + a⟩ = c.
--
-- The point q + a is the crossing of the edge with the line ⟨u,·⟩ = c, the
-- same blended point as Arithmetic.CutIntersection.Cut. Replacing e by the
-- two collinear pieces a, b does not change the walk's vertices except for
-- the crossing, and is the first step in writing the clipped polygon as the
-- original edge list with one run replaced by its chord
-- (Arithmetic.ClipChord).
module Arithmetic.ClipExit where

open import Arithmetic.ConvexSplit using (Point; add; scale)
open import Arithmetic.ProjectionChain using (Vec; dot; vertices)
open import Data.List.Base using (List; []; _∷_; _++_; map)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.Product.Base using (_×_; _,_; ∃; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality using (subst₂; subst)
open import Data.Rational.Base using (ℚ; 0ℚ; 1ℚ; _+_; _-_; _*_; -_; _≤_; _<_; 1/_; Positive; NonZero; positive)
import Data.Rational.Properties as Q
open import Data.Rational.Tactic.RingSolver using (solve-∀)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂)
open import Relation.Nullary.Decidable using (yes; no)
open import Relation.Nullary.Negation.Core using (contradiction)

-- Walk p E q: the edges E lead from p to q.
data Walk : Point → List Vec → Point → Set where
  nil  : ∀ {p} → Walk p [] p
  cons : ∀ {p e es q} → Walk (add p e) es q → Walk p (e ∷ es) q

-- The crossing parameter of a falling edge: t (x − y) = x − c.
sub-pos : ∀ {x y} → y < x → 0ℚ < x - y
sub-pos {x} {y} y<x = subst (_< x - y) (Q.+-inverseʳ y) (Q.+-monoˡ-< (- y) y<x)

sub-nonNeg : ∀ {x y} → y ≤ x → 0ℚ ≤ x - y
sub-nonNeg {x} {y} y≤x = subst (_≤ x - y) (Q.+-inverseʳ y) (Q.+-monoˡ-≤ (- y) y≤x)

ratio : ∀ x y c → c ≤ x → y < c →
  ∃ λ t → 0ℚ ≤ t × t ≤ 1ℚ × t * (x - y) ≡ x - c
ratio x y c c≤x y<c = t , 0≤t , t≤1 , eq
  where
  y<x : y < x
  y<x = Q.<-≤-trans y<c c≤x
  0<d : 0ℚ < x - y
  0<d = sub-pos y<x
  instance
    d-pos : Positive (x - y)
    d-pos = positive 0<d
    d-nz : NonZero (x - y)
    d-nz = Q.pos⇒nonZero (x - y)
  t : ℚ
  t = (x - c) * (1/ (x - y))
  eq : t * (x - y) ≡ x - c
  eq = trans (Q.*-assoc (x - c) (1/ (x - y)) (x - y))
         (trans (cong ((x - c) *_) (Q.*-inverseˡ (x - y)))
                (Q.*-identityʳ (x - c)))
  0≤t : 0ℚ ≤ t
  0≤t = Q.*-cancelʳ-≤-pos (x - y)
          (subst₂ _≤_ (sym (Q.*-zeroˡ (x - y))) (sym eq) (sub-nonNeg c≤x))
  t≤1 : t ≤ 1ℚ
  t≤1 = Q.*-cancelʳ-≤-pos (x - y)
          (subst₂ _≤_ (sym eq) (sym (Q.*-identityˡ (x - y)))
            (Q.+-monoʳ-≤ x (Q.neg-antimono-≤ (Q.<⇒≤ y<c))))

private
  dot-add : ∀ u p e → dot u (add p e) ≡ dot u p + dot u e
  dot-add (u₁ , u₂) (p₁ , p₂) (e₁ , e₂) = lem u₁ u₂ p₁ p₂ e₁ e₂
    where
    lem : ∀ u₁ u₂ p₁ p₂ e₁ e₂ →
      u₁ * (p₁ + e₁) + u₂ * (p₂ + e₂) ≡ (u₁ * p₁ + u₂ * p₂) + (u₁ * e₁ + u₂ * e₂)
    lem = solve-∀

  dot-scale : ∀ u t e → dot u (scale t e) ≡ t * dot u e
  dot-scale (u₁ , u₂) t (e₁ , e₂) = lem u₁ u₂ t e₁ e₂
    where
    lem : ∀ u₁ u₂ t e₁ e₂ → u₁ * (t * e₁) + u₂ * (t * e₂) ≡ t * (u₁ * e₁ + u₂ * e₂)
    lem = solve-∀

  split-edge : ∀ t e → add (scale t e) (scale (1ℚ - t) e) ≡ e
  split-edge t (e₁ , e₂) = cong₂ _,_ (lem t e₁) (lem t e₂)
    where
    lem : ∀ t x → t * x + (1ℚ - t) * x ≡ x
    lem = solve-∀

  cross-lem : ∀ x g t c → t * (x - (x + g)) ≡ x - c → x + t * g ≡ c
  cross-lem x g t c h = trans (lem₁ x t g) (trans (cong (λ z → x - z) (sym h′)) (sym (lem₂ x c)))
    where
    lem₁ : ∀ x t g → x + t * g ≡ x - (- (t * g))
    lem₁ = solve-∀
    lem₂ : ∀ x c → c ≡ x - (x - c)
    lem₂ = solve-∀
    lem₃ : ∀ x g t → t * (x - (x + g)) ≡ - (t * g)
    lem₃ = solve-∀
    h′ : x - c ≡ - (t * g)
    h′ = trans (sym h) (lem₃ x g t)

-- The first edge of the walk that leaves ⟨u,·⟩ ≥ c.
record Crossing (u : Vec) (c : ℚ) (p : Point) (E : List Vec) : Set where
  field
    E₁ E₃ : List Vec
    ed q  : Vec
    t     : ℚ
    walk    : Walk p E₁ q
    split   : E ≡ E₁ ++ ed ∷ E₃
    before  : All (c ≤_) (map (dot u) (vertices p E₁))
    inside  : c ≤ dot u q
    outside : dot u (add q ed) < c
    t≥0     : 0ℚ ≤ t
    t≤1     : t ≤ 1ℚ
    on-line : dot u (add q (scale t ed)) ≡ c
    pieces  : add (scale t ed) (scale (1ℚ - t) ed) ≡ ed

data Exit (u : Vec) (c : ℚ) (p : Point) (E : List Vec) : Set where
  stays : All (c ≤_) (map (dot u) (vertices p E)) → Exit u c p E
  exits : Crossing u c p E → Exit u c p E

private
  prepend : ∀ u c p es e → c ≤ dot u p → Crossing u c (add p e) es → Crossing u c p (e ∷ es)
  prepend u c p es e c≤p X = record
    { E₁ = e ∷ E₁ ; E₃ = E₃ ; ed = ed ; q = q ; t = t
    ; walk = cons walk ; split = cong (e ∷_) split
    ; before = c≤p ∷ before ; inside = inside ; outside = outside
    ; t≥0 = t≥0 ; t≤1 = t≤1 ; on-line = on-line ; pieces = pieces }
    where open Crossing X

first-exit : ∀ u c p E → c ≤ dot u p → Exit u c p E
first-exit u c p [] c≤p = stays (c≤p ∷ [])
first-exit u c p (e ∷ es) c≤p with c Q.≤? dot u (add p e)
... | yes c≤pe = step (first-exit u c (add p e) es c≤pe)
  where
  step : Exit u c (add p e) es → Exit u c p (e ∷ es)
  step (stays all) = stays (c≤p ∷ all)
  step (exits X)   = exits (prepend u c p es e c≤p X)
... | no ¬c≤pe = exits record
        { E₁ = [] ; E₃ = es ; ed = e ; q = p
        ; t = t ; walk = nil ; split = refl ; before = c≤p ∷ []
        ; inside = c≤p ; outside = y<c
        ; t≥0 = proj₁ (proj₂ R) ; t≤1 = proj₁ (proj₂ (proj₂ R))
        ; on-line = line
        ; pieces = split-edge t e }
  where
  y<c : dot u (add p e) < c
  y<c = Q.≰⇒> ¬c≤pe
  R = ratio (dot u p) (dot u (add p e)) c c≤p y<c
  t = proj₁ R
  eq = proj₂ (proj₂ (proj₂ R))
  line : dot u (add p (scale t e)) ≡ c
  line = trans (dot-add u p (scale t e))
    (trans (cong (dot u p +_) (dot-scale u t e))
      (cross-lem (dot u p) (dot u e) t c
        (subst (λ y → t * (dot u p - y) ≡ dot u p - c) (dot-add u p e) eq)))
