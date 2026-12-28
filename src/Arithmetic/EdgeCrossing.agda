{-# OPTIONS --safe --without-K #-}
-- Where an edge meets a line.
--
-- Let the edge from q to q + e have its ends on different sides of the line
-- ⟨u,·⟩ = c: one end in {⟨u,·⟩ ≥ c}, the other in {⟨u,·⟩ < c}. Then
-- ⟨u, q + t·e⟩ = c for some t with 0 ≤ t ≤ 1 (`edge-crossing`). The edge may
-- fall (leave the half-plane) or rise (enter it). A rising edge is a falling
-- edge walked backwards, with parameter 1 − t.
--
-- Used by Arithmetic.ClipExit (falling) and Arithmetic.ClipEntry (rising).
module Arithmetic.EdgeCrossing where

open import Arithmetic.ConvexSplit using (Point; add; scale)
open import Arithmetic.ProjectionChain using (Vec; dot)
open import Data.Product.Base using (_×_; _,_; ∃)
open import Data.Rational.Base using (ℚ; 0ℚ; 1ℚ; _+_; _-_; _*_; -_; _≤_; _<_; 1/_; Positive; NonZero; positive)
import Data.Rational.Properties as Q
open import Data.Rational.Tactic.RingSolver using (solve-∀)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst; subst₂)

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

private
  back : ∀ x c → x - (x - c) ≡ c
  back = solve-∀

cross-lem : ∀ x g t c → t * (x - (x + g)) ≡ x - c → x + t * g ≡ c
cross-lem x g t c h = trans (lem x g t) (trans (cong (λ z → x - z) h) (back x c))
  where
  lem : ∀ x g t → x + t * g ≡ x - t * (x - (x + g))
  lem = solve-∀

rise-lem : ∀ x g t c → t * ((x + g) - x) ≡ (x + g) - c → x + (1ℚ - t) * g ≡ c
rise-lem x g t c h = trans (lem x g t) (trans (cong (λ z → (x + g) - z) h) (back (x + g) c))
  where
  lem : ∀ x g t → x + (1ℚ - t) * g ≡ (x + g) - t * ((x + g) - x)
  lem = solve-∀

-- The edge from q to q + e has its ends on different sides of ⟨u,·⟩ = c.
Falls Rises : Vec → Point → Vec → ℚ → Set
Falls u q e c = c ≤ dot u q × dot u (add q e) < c
Rises u q e c = dot u q < c × c ≤ dot u (add q e)

edge-crossing : ∀ u q e c → Falls u q e c ⊎ Rises u q e c →
  ∃ λ t → 0ℚ ≤ t × t ≤ 1ℚ × dot u (add q (scale t e)) ≡ c
edge-crossing u q e c = λ where
    (inj₁ (inside , outside)) → fall (ratio _ _ c inside outside)
    (inj₂ (outside , inside)) → rise (ratio _ _ c inside outside)
  where
  x g y : ℚ
  x = dot u q
  g = dot u e
  y = dot u (add q e)

  on-line : ∀ t → x + t * g ≡ c → dot u (add q (scale t e)) ≡ c
  on-line t h = trans (dot-add u q (scale t e)) (trans (cong (x +_) (dot-scale u t e)) h)

  fall : (∃ λ t → 0ℚ ≤ t × t ≤ 1ℚ × t * (x - y) ≡ x - c) →
    ∃ λ t → 0ℚ ≤ t × t ≤ 1ℚ × dot u (add q (scale t e)) ≡ c
  fall (t , t≥0 , t≤1 , h) = t , t≥0 , t≤1 ,
    on-line t (cross-lem x g t c (subst (λ z → t * (x - z) ≡ x - c) (dot-add u q e) h))

  rise : (∃ λ t → 0ℚ ≤ t × t ≤ 1ℚ × t * (y - x) ≡ y - c) →
    ∃ λ t → 0ℚ ≤ t × t ≤ 1ℚ × dot u (add q (scale t e)) ≡ c
  rise (t , t≥0 , t≤1 , h) = 1ℚ - t , sub-nonNeg t≤1 , Q.+-monoʳ-≤ 1ℚ (Q.neg-antimono-≤ t≥0) ,
    on-line (1ℚ - t) (rise-lem x g t c (subst (λ z → t * (z - x) ≡ z - c) (dot-add u q e) h))
