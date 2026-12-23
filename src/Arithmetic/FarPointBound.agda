{-# OPTIONS --safe --without-K #-}
-- The far-point excess bound e ≤ ρ²/(t−ρ) in an ordered domain.
--
-- Eto, The Integers We Thought We Knew, Lemma A.6(d):
-- https://hexagonmath.org/pdf/2612.04265v1#page=44
-- Algebraic replacement of the integral estimate: the factor π/2 is replaced
-- by a constant independent of arcs and trigonometry, valid for t ≥ 2ρ.
--
-- Data, all in an ordered domain K with embedding ι : ℚ → K.
--   ρ, t ∈ ℚ with 0 < ρ < t; u = t − ρ.
--   a        a length of the vector (u, ρ): 0 ≤ a, a² = ι(u² + ρ²).
--   H        the half perimeter of the hexagon of Arithmetic.FarPointHexagon,
--            H = ι(2ρ) + a + a.
--   W        the width of the hull of S ∪ {c − (t,0), c + (t,0)}, S in the
--            square of radius ρ about c.
--   Δ        the price of that site set.
--   T        the price of the two far points.
-- Hypotheses of `far-point-excess`, each a field of the one-step setting
-- (Arithmetic.CutStep.SettingOver):
--   width-bound  W ≤ H       the hull lies in the hexagon and half perimeter is
--                            monotone (Arithmetic.FarPointMonotone);
--   wire         T = ι(2t)   the price of two sites is their distance;
--   grows        T ≤ Δ       price is monotone under inclusion.
-- Conclusion: W − Δ ≤ ι b for every b with u·b = ρ² (b = ρ²/(t−ρ)), and for
-- t ≥ 2ρ also W − Δ ≤ ι c for every c with t·c = 2ρ².
module Arithmetic.FarPointBound where

open import Arithmetic.FarPointSqrt using (module Domain)
open import Arithmetic.OrderedDomain using (OrderedDomain; module Lemmas)
open import Arithmetic.OrderedDomainLength using (Embedding; module Lengths)
open import Data.Rational.Base as ℚ using (ℚ; 0ℚ) renaming (_+_ to _+ℚ_; _-_ to _-ℚ_; _*_ to _*ℚ_; _≤_ to _≤ℚ_; _<_ to _<ℚ_)
import Data.Rational.Properties as Q
open import Data.Product.Base using (_,_)
open import Data.Rational.Tactic.RingSolver using (solve-∀)
open import Arithmetic.RationalOrderedDomain using (ℚ-domain)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst)

private
  module QL = Lemmas ℚ-domain

  -- (u+u)(u + b h) = (u+u)u + (u b)(h+h)
  enclosure-arith : ∀ u b h → (u +ℚ u) *ℚ (u +ℚ b *ℚ h) ≡ (u +ℚ u) *ℚ u +ℚ (u *ℚ b) *ℚ (h +ℚ h)
  enclosure-arith = solve-∀

  -- hexagon half perimeter ≤ 2t + b once 2a ≤ 2u + b
  half-arith : ∀ ρ u b h → (ρ +ℚ ρ) +ℚ ((u +ℚ b *ℚ h) +ℚ (u +ℚ b *ℚ h)) ≡ ((ρ +ℚ u) +ℚ (ρ +ℚ u)) +ℚ b *ℚ (h +ℚ h)
  half-arith = solve-∀

  -- nonnegative b from u b = ρ²
  b-nonneg : ∀ u ρ b → 0ℚ <ℚ u → u *ℚ b ≡ ρ *ℚ ρ → 0ℚ ≤ℚ b
  b-nonneg u ρ b 0<u eq = QL.*-cancelˡ-≤-pos {0ℚ} {b} u (Q.<⇒≤ 0<u , Q.<⇒≢ 0<u)
    (Q.≤-trans (Q.≤-reflexive (Q.*-zeroʳ u)) (Q.≤-trans (QL.square≥0 ρ) (Q.≤-reflexive (sym eq))))

  -- ρ²/(t−ρ) ≤ 2ρ²/t for t ≥ 2ρ.
  b≤c : ∀ (ρ t b c : ℚ) → 0ℚ <ℚ ρ → ρ <ℚ t → (ρ +ℚ ρ) ≤ℚ t →
    (t -ℚ ρ) *ℚ b ≡ ρ *ℚ ρ → t *ℚ c ≡ ρ *ℚ ρ +ℚ ρ *ℚ ρ → b ≤ℚ c
  b≤c ρ t b c 0<ρ ρ<t 2ρ≤t ub tc =
    QL.*-cancelˡ-≤-pos {b} {c} t (Q.<⇒≤ 0<t , Q.<⇒≢ 0<t)
      (Q.≤-trans (Q.≤-reflexive (split ρ t b))
        (Q.≤-trans (Q.+-mono-≤ (Q.≤-reflexive ub) (QL.*-monoʳ-≤-nonneg {ρ} {t -ℚ ρ} b 0≤b ρ≤u))
          (Q.≤-trans (Q.+-mono-≤ (Q.≤-refl {ρ *ℚ ρ}) (Q.≤-reflexive ub)) (Q.≤-reflexive (sym tc)))))
    where
    0<t : 0ℚ <ℚ t
    0<t = Q.<-trans 0<ρ ρ<t
    0<u : 0ℚ <ℚ t -ℚ ρ
    0<u = subst (_<ℚ t -ℚ ρ) (Q.+-inverseʳ ρ) (Q.+-monoˡ-< (ℚ.- ρ) ρ<t)
    0≤b : 0ℚ ≤ℚ b
    0≤b = b-nonneg (t -ℚ ρ) ρ b 0<u ub
    ρ≤u : ρ ≤ℚ t -ℚ ρ
    ρ≤u = QL.nonneg-sub (subst (0ℚ ≤ℚ_) (lem ρ t) (QL.sub-nonneg 2ρ≤t))
      where lem : ∀ ρ t → t ℚ.+ ℚ.- (ρ +ℚ ρ) ≡ (t -ℚ ρ) +ℚ ℚ.- ρ
            lem = solve-∀
    split : ∀ ρ t b → t *ℚ b ≡ (t -ℚ ρ) *ℚ b +ℚ ρ *ℚ b
    split = solve-∀

module _ (K : OrderedDomain) (E : Embedding K) where
  open OrderedDomain K
  open Lemmas K
  open Embedding E
  open Lengths K E using (IsLenK; mkLen)
  open S using (solve; _:+_; _:*_; :-_; _:=_)

  half : ℚ
  half = ℚ.½

  half+half : half +ℚ half ≡ ℚ.1ℚ
  half+half = refl

  -- 2a ≤ 2u + b  for a length a of (u, ρ) and u b = ρ².
  hexagon-half-bound : ∀ (ρ u b : ℚ) {a} → 0ℚ <ℚ u → u *ℚ b ≡ ρ *ℚ ρ →
    IsLenK (u , ρ) a → (a + a) ≤ ι ((u +ℚ u) +ℚ b)
  hexagon-half-bound ρ u b {a} 0<u ub (mkLen _ sq) =
    ≤-trans (+-mono-≤ a≤q a≤q)
      (≤-reflexive (trans (sym (ι-+ q q)) (cong ι q+q)))
    where
    q : ℚ
    q = u +ℚ b *ℚ half
    rel : (u +ℚ u) *ℚ q ≡ (u +ℚ u) *ℚ u +ℚ ρ *ℚ ρ
    rel = trans (enclosure-arith u b half)
      (cong ((u +ℚ u) *ℚ u +ℚ_) (trans (cong₂ _*ℚ_ ub half+half) (Q.*-identityʳ (ρ *ℚ ρ))))
    a≤q : a ≤ ι q
    a≤q = Domain.sqrt-enclosure K E u ρ q 0<u sq rel
    q+q : q +ℚ q ≡ (u +ℚ u) +ℚ b
    q+q = trans (solve-∀′ u b half) (cong ((u +ℚ u) +ℚ_) (trans (cong (b *ℚ_) half+half) (Q.*-identityʳ b)))
      where solve-∀′ : ∀ u b h → (u +ℚ b *ℚ h) +ℚ (u +ℚ b *ℚ h) ≡ (u +ℚ u) +ℚ b *ℚ (h +ℚ h)
            solve-∀′ = solve-∀

  -- The far-point excess.
  far-point-excess : ∀ (ρ t b : ℚ) {a W Δ T} → 0ℚ <ℚ ρ → ρ <ℚ t → (t -ℚ ρ) *ℚ b ≡ ρ *ℚ ρ →
    IsLenK (t -ℚ ρ , ρ) a →
    W ≤ ι (ρ +ℚ ρ) + (a + a) →       -- hull in the hexagon, half perimeter monotone
    T ≡ ι (t +ℚ t) →                 -- wire law
    T ≤ Δ →                          -- monotone price
    W + - Δ ≤ ι b
  far-point-excess ρ t b {a} {W} {Δ} {T} 0<ρ ρ<t ub la wb wire grows =
    ≤-trans (+-mono-≤ wb (neg-antimono-≤ grows))
      (≤-trans (+-monoˡ-≤ (- T) (+-monoʳ-≤ (ι (ρ +ℚ ρ)) hb))
        (≤-reflexive tail))
    where
    u = t -ℚ ρ
    0<u : 0ℚ <ℚ u
    0<u = subst (_<ℚ t -ℚ ρ) (Q.+-inverseʳ ρ) (Q.+-monoˡ-< (ℚ.- ρ) ρ<t)
    hb : a + a ≤ ι ((u +ℚ u) +ℚ b)
    hb = hexagon-half-bound ρ u b 0<u ub la
    tail : (ι (ρ +ℚ ρ) + ι ((u +ℚ u) +ℚ b)) + - T ≡ ι b
    tail = trans (cong (λ z → (ι (ρ +ℚ ρ) + ι ((u +ℚ u) +ℚ b)) + - z) wire)
      (trans (cong (_+ - ι (t +ℚ t)) (sym (ι-+ (ρ +ℚ ρ) ((u +ℚ u) +ℚ b))))
        (trans (cong (λ z → ι z + - ι (t +ℚ t)) arith)
          (trans (cong (_+ - ι (t +ℚ t)) (ι-+ (t +ℚ t) b))
            (solve 2 (λ x y → ((x :+ y) :+ (:- x)) := y) refl (ι (t +ℚ t)) (ι b)))))
      where
      arith : (ρ +ℚ ρ) +ℚ ((u +ℚ u) +ℚ b) ≡ (t +ℚ t) +ℚ b
      arith = lem ρ t b
        where lem : ∀ ρ t b → (ρ +ℚ ρ) +ℚ (((t -ℚ ρ) +ℚ (t -ℚ ρ)) +ℚ b) ≡ (t +ℚ t) +ℚ b
              lem = solve-∀

  -- For t ≥ 2ρ: W − Δ ≤ ι c whenever t c = 2ρ².
  far-point-excess-2/t : ∀ (ρ t b c : ℚ) {a W Δ T} → 0ℚ <ℚ ρ → ρ <ℚ t → (ρ +ℚ ρ) ≤ℚ t →
    (t -ℚ ρ) *ℚ b ≡ ρ *ℚ ρ → t *ℚ c ≡ ρ *ℚ ρ +ℚ ρ *ℚ ρ →
    IsLenK (t -ℚ ρ , ρ) a → W ≤ ι (ρ +ℚ ρ) + (a + a) → T ≡ ι (t +ℚ t) → T ≤ Δ →
    W + - Δ ≤ ι c
  far-point-excess-2/t ρ t b c 0<ρ ρ<t 2ρ≤t ub tc la wb wire grows =
    ≤-trans (far-point-excess ρ t b 0<ρ ρ<t ub la wb wire grows) (ι-≤ (b≤c ρ t b c 0<ρ ρ<t 2ρ≤t ub tc))
