{-# OPTIONS --safe --without-K #-}
-- Eto, The Integers We Thought We Knew, Corollary A.4(c).
-- https://hexagonmath.org/pdf/2612.04265v1#page=44
-- An affine rational form of a Point commutes with Blend.mix, because
-- mix uses the same convex weights u, v on both coordinates and
-- u + v = 1 absorbs the constant term. Consequently its value at a
-- blend lies between any pair of bounds common to both endpoints,
-- without first deciding which endpoint value is smaller.
module Arithmetic.ProjectionBlend where

open import Arithmetic.ConvexSplit
open import Data.Rational.Base using (ℚ; _+_; _*_; _≤_; nonNegative)
import Data.Rational.Properties as Q
open import Data.Rational.Tactic.RingSolver using (solve-∀)
open import Data.Product.Base using (_×_; _,_)
open import Relation.Binary.PropositionalEquality using (_≡_; cong; trans; sym)

-- cx * x + cy * y + c0, the general affine rational functional on Point.
record AffineForm : Set where
  constructor affine
  field
    cx cy c0 : ℚ

  eval : Point → ℚ
  eval (x , y) = cx * x + cy * y + c0

module Projection {a b} (s : Split a b) (f : AffineForm) where
  open Split s
  open AffineForm f

  private
    identity : ∀ cx cy c0 u v px py qx qy →
      cx * (u * px + v * qx) + cy * (u * py + v * qy) + (u + v) * c0 ≡
      u * (cx * px + cy * py + c0) + v * (cx * qx + cy * qy + c0)
    identity = solve-∀

    c0≡[u+v]*c0 : c0 ≡ (u + v) * c0
    c0≡[u+v]*c0 = trans (sym (Q.*-identityˡ c0)) (cong (_* c0) (sym unit))

  commute : ∀ p q → eval (Blend.mix s p q) ≡ u * eval p + v * eval q
  commute (px , py) (qx , qy) =
    trans (cong (λ t → cx * (u * px + v * qx) + cy * (u * py + v * qy) + t)
                c0≡[u+v]*c0)
          (identity cx cy c0 u v px py qx qy)

  lo-bound : ∀ {lo} p q → lo ≤ eval p → lo ≤ eval q →
    lo ≤ eval (Blend.mix s p q)
  lo-bound {lo} p q lo≤p lo≤q =
    Q.≤-trans (Q.≤-reflexive (sym lo≡u*lo+v*lo))
      (Q.≤-trans (Q.+-mono-≤ (u*-mono lo≤p) (v*-mono lo≤q))
        (Q.≤-reflexive (sym (commute p q))))
    where
    instance
      u-nn = nonNegative left⁺
      v-nn = nonNegative right⁺
    u*-mono : lo ≤ eval p → u * lo ≤ u * eval p
    u*-mono = Q.*-monoˡ-≤-nonNeg u
    v*-mono : lo ≤ eval q → v * lo ≤ v * eval q
    v*-mono = Q.*-monoˡ-≤-nonNeg v
    lo≡u*lo+v*lo : u * lo + v * lo ≡ lo
    lo≡u*lo+v*lo = trans (sym (Q.*-distribʳ-+ lo u v))
      (trans (cong (_* lo) unit) (Q.*-identityˡ lo))

  hi-bound : ∀ {hi} p q → eval p ≤ hi → eval q ≤ hi →
    eval (Blend.mix s p q) ≤ hi
  hi-bound {hi} p q p≤hi q≤hi =
    Q.≤-trans (Q.≤-reflexive (commute p q))
      (Q.≤-trans (Q.+-mono-≤ (u*-mono p≤hi) (v*-mono q≤hi))
        (Q.≤-reflexive hi≡u*hi+v*hi))
    where
    instance
      u-nn = nonNegative left⁺
      v-nn = nonNegative right⁺
    u*-mono : eval p ≤ hi → u * eval p ≤ u * hi
    u*-mono = Q.*-monoˡ-≤-nonNeg u
    v*-mono : eval q ≤ hi → v * eval q ≤ v * hi
    v*-mono = Q.*-monoˡ-≤-nonNeg v
    hi≡u*hi+v*hi : u * hi + v * hi ≡ hi
    hi≡u*hi+v*hi = trans (sym (Q.*-distribʳ-+ hi u v))
      (trans (cong (_* hi) unit) (Q.*-identityˡ hi))

  between : ∀ {lo hi} p q → lo ≤ eval p → eval p ≤ hi →
    lo ≤ eval q → eval q ≤ hi →
    (lo ≤ eval (Blend.mix s p q)) × (eval (Blend.mix s p q) ≤ hi)
  between p q lo≤p p≤hi lo≤q q≤hi = lo-bound p q lo≤p lo≤q , hi-bound p q p≤hi q≤hi
