{-# OPTIONS --safe --without-K #-}
-- Eto, The Integers We Thought We Knew, Corollary A.6-A.10.
-- https://hexagonmath.org/pdf/2612.04265v1#page=44
-- Given an affine form f with f(p) > 0 > f(q), normalize the masses
-- -f(q) and f(p) with ConvexSplit.split and blend p, q with the
-- resulting weights. The blended point is the unique point of the
-- segment p-q with f-value zero, i.e. it lies on the line f = 0.
module Arithmetic.CutIntersection where

open import Arithmetic.ConvexSplit
open import Arithmetic.ProjectionBlend
open import Data.Rational.Base
  using (ℚ; 0ℚ; 1ℚ; _+_; _-_; _*_; -_; 1/_; _<_; _≤_; Positive; NonZero;
         positive)
import Data.Rational.Properties as Q
open import Relation.Binary.PropositionalEquality
  using (_≡_; refl; cong; trans; sym)

module Cut (f : AffineForm) {p q : Point}
           (fp>0 : 0ℚ < AffineForm.eval f p)
           (fq<0 : AffineForm.eval f q < 0ℚ) where

  open AffineForm f

  -- The two positive masses: the magnitude of the negative value at q,
  -- and the positive value at p.
  a b : ℚ
  a = - eval q
  b = eval p

  a>0 : 0ℚ < a
  a>0 = Q.neg-antimono-< fq<0

  a⁺ : 0ℚ ≤ a
  a⁺ = Q.<⇒≤ a>0

  b⁺ : 0ℚ ≤ b
  b⁺ = Q.<⇒≤ fp>0

  s : Split a b
  s = split a b a⁺ b⁺

  open Split s
  open Blend s using (mix)

  -- The blended cut point on the segment p-q.
  cut : Point
  cut = mix p q

  private
    t : ℚ
    t = a + b

    t>0 : 0ℚ < t
    t>0 rewrite sym (Q.+-identityʳ 0ℚ) = Q.+-mono-< a>0 fp>0

    instance
      t-pos : Positive t
      t-pos = positive t>0
      t-nz : NonZero t
      t-nz = Q.pos⇒nonZero t

    r : ℚ
    r = (1/ t) {{t-nz}}

    r*t≡1 : r * t ≡ 1ℚ
    r*t≡1 = Q.*-inverseˡ t {{t-nz}}

    u≡r*a : u ≡ r * a
    u≡r*a = trans (sym (Q.*-identityˡ u))
              (trans (cong (_* u) (sym r*t≡1))
                (trans (Q.*-assoc r t u) (cong (r *_) left-mass)))

    v≡r*b : v ≡ r * b
    v≡r*b = trans (sym (Q.*-identityˡ v))
              (trans (cong (_* v) (sym r*t≡1))
                (trans (Q.*-assoc r t v) (cong (r *_) right-mass)))

    -- u * b and v * a are both r * (a * b), hence equal.
    u*b≡v*a : u * b ≡ v * a
    u*b≡v*a =
      trans (cong (_* b) u≡r*a)
        (trans (Q.*-assoc r a b)
          (trans (cong (r *_) (Q.*-comm a b))
            (trans (sym (Q.*-assoc r b a))
              (cong (_* a) (sym v≡r*b)))))

  open Projection s f

  -- The affine value at the cut point is exactly zero: it lies on the
  -- line f = 0 determined by f(p) > 0 > f(q).
  on-line : eval cut ≡ 0ℚ
  on-line =
    trans (commute p q)
      (trans (cong (λ z → u * b + v * z) eval-q≡-a)
        (trans (cong (u * b +_) (sym (Q.neg-distribʳ-* v a)))
          (trans (cong (_+ (- (v * a))) u*b≡v*a)
            (Q.+-inverseʳ (v * a)))))
    where
    neg-neg : ∀ x → x ≡ - (- x)
    neg-neg x = trans (sym (Q.+-identityʳ x))
                  (trans (cong (x +_) (sym (Q.+-inverseʳ (- x))))
                    (trans (sym (Q.+-assoc x (- x) (- (- x))))
                      (trans (cong (_+ (- (- x))) (Q.+-inverseʳ x))
                        (Q.+-identityˡ (- (- x))))))

    eval-q≡-a : eval q ≡ - a
    eval-q≡-a = neg-neg (eval q)
