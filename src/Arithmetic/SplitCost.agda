{-# OPTIONS --safe --without-K #-}
-- Route bounds for one splitting step, after removing the base wire cost.
--
-- Setting (Eto, "The Integers We Thought We Knew", arXiv:2612.04265v1,
-- Lemma A.14(iii)). A point q lies on the segment from x0 to x1, so the
-- two segment lengths a = |x0 − q| and b = |q − x1| satisfy a + b = d.
-- A wire of unit cost L runs along the whole segment (base cost d·L).
-- The upper route replaces the wire on [q, x1] by one of unit cost L₊;
-- the lower route replaces the wire on [x0, q] by one of unit cost L₋.
-- In the source L = log R, L₊ = log R₊, L₋ = log R₋, and the route
-- costs are |x0 − q| log R + |q − x1| log R₊ and
-- |x0 − q| log R₋ + |q − x1| log R.
--
-- Result. If a + b = d then
--   a·L + b·L₊ = d·L + b·(L₊ − L)     (upper shift)
--   a·L₋ + b·L = d·L + a·(L₋ − L)     (lower shift)
-- so any value F bounded by a route cost satisfies F − d·L ≤ shift.
-- Both endpoints q = x0 (a = 0) and q = x1 (b = 0) are included: the
-- identities need no positivity, and the endpoint shifts are computed
-- below.
--
-- Costs live in ℤ, so the lower shift may be negative (L₋ < L in the
-- source). The identities hold in any commutative ring; only `_≤_`
-- compatibility with addition is used for the bounds. Nonnegativity of
-- a, b, L, L₊, L₋ is not needed. This is the elementary arithmetic
-- step behind Lemma A.14(iii), not a new result.
module Arithmetic.SplitCost where

open import Data.Integer.Base using (ℤ; _+_; _-_; -_; _*_; _≤_; 0ℤ)
import Data.Integer.Properties as ZP
open import Data.Integer.Tactic.RingSolver using (solve-∀)
open import Relation.Binary.PropositionalEquality
  using (_≡_; refl; cong; sym; subst)

------------------------------------------------------------------------
-- Exact shift identities (ring identities; d is eliminated via a + b).

private
  upper-ring : ∀ a b L L₊ → a * L + b * L₊ ≡ (a + b) * L + b * (L₊ - L)
  upper-ring = solve-∀

  lower-ring : ∀ a b L L₋ → a * L₋ + b * L ≡ (a + b) * L + a * (L₋ - L)
  lower-ring = solve-∀

upper-route-shift : ∀ a b d L L₊ → a + b ≡ d →
                    a * L + b * L₊ ≡ d * L + b * (L₊ - L)
upper-route-shift a b d L L₊ refl = upper-ring a b L L₊

lower-route-shift : ∀ a b d L L₋ → a + b ≡ d →
                    a * L₋ + b * L ≡ d * L + a * (L₋ - L)
lower-route-shift a b d L L₋ refl = lower-ring a b L L₋

------------------------------------------------------------------------
-- Bounds after subtracting the base wire cost d·L.

private
  -- F ≤ c + s  ⇒  F − c ≤ s.
  sub-base : ∀ F c s → F ≤ c + s → F - c ≤ s
  sub-base F c s h =
    subst (F - c ≤_) (cancel c s) (ZP.+-monoˡ-≤ (- c) h)
    where
    cancel : ∀ c s → c + s - c ≡ s
    cancel = solve-∀

upper-split-bound : ∀ {F a b d L L₊} → a + b ≡ d →
                    F ≤ a * L + b * L₊ → F - d * L ≤ b * (L₊ - L)
upper-split-bound {F} {a} {b} {d} {L} {L₊} e h =
  sub-base F (d * L) (b * (L₊ - L))
    (subst (F ≤_) (upper-route-shift a b d L L₊ e) h)

lower-split-bound : ∀ {F a b d L L₋} → a + b ≡ d →
                    F ≤ a * L₋ + b * L → F - d * L ≤ a * (L₋ - L)
lower-split-bound {F} {a} {b} {d} {L} {L₋} e h =
  sub-base F (d * L) (a * (L₋ - L))
    (subst (F ≤_) (lower-route-shift a b d L L₋ e) h)

------------------------------------------------------------------------
-- Endpoints. At q = x1 (b = 0) the upper shift vanishes; at q = x0
-- (a = 0) the lower shift vanishes. At the opposite endpoint the shift
-- is the full d·(L₊ − L), resp. d·(L₋ − L).

upper-shift-at-x1 : ∀ L₊ L → 0ℤ * (L₊ - L) ≡ 0ℤ
upper-shift-at-x1 L₊ L = ZP.*-zeroˡ (L₊ - L)

lower-shift-at-x0 : ∀ L₋ L → 0ℤ * (L₋ - L) ≡ 0ℤ
lower-shift-at-x0 L₋ L = ZP.*-zeroˡ (L₋ - L)

upper-split-bound-x0 : ∀ {F d L L₊} →
                       F ≤ 0ℤ * L + d * L₊ → F - d * L ≤ d * (L₊ - L)
upper-split-bound-x0 {F} {d} {L} {L₊} =
  upper-split-bound {F} {0ℤ} {d} {d} {L} {L₊} (ZP.+-identityˡ d)

lower-split-bound-x1 : ∀ {F d L L₋} →
                       F ≤ d * L₋ + 0ℤ * L → F - d * L ≤ d * (L₋ - L)
lower-split-bound-x1 {F} {d} {L} {L₋} =
  lower-split-bound {F} {d} {0ℤ} {d} {L} {L₋} (ZP.+-identityʳ d)

upper-split-bound-x1 : ∀ {F d L L₊} →
                       F ≤ d * L + 0ℤ * L₊ → F - d * L ≤ 0ℤ
upper-split-bound-x1 {F} {d} {L} {L₊} h =
  subst (F - d * L ≤_) (upper-shift-at-x1 L₊ L)
    (upper-split-bound {F} {d} {0ℤ} {d} {L} {L₊} (ZP.+-identityʳ d) h)

lower-split-bound-x0 : ∀ {F d L L₋} →
                       F ≤ 0ℤ * L₋ + d * L → F - d * L ≤ 0ℤ
lower-split-bound-x0 {F} {d} {L} {L₋} h =
  subst (F - d * L ≤_) (lower-shift-at-x0 L₋ L)
    (lower-split-bound {F} {0ℤ} {d} {d} {L} {L₋} (ZP.+-identityˡ d) h)
