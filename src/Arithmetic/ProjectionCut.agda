{-# OPTIONS --safe --without-K #-}
-- Length of two overlapping closed intervals on the line.
--
-- For integers a ≤ b and c ≤ d with max(a, c) ≤ min(b, d),
--   (b − a) + (d − c) = (max(b, d) − min(a, c)) + (min(b, d) − max(a, c)).
-- The first summand on the right is the length of the hull and the second
-- is the length of the intersection. The same identity is the width law
-- for a cut whose two pieces project onto the intervals, whose hull
-- projects onto the union, and whose seam projects onto the overlap.
--
-- Eto, The Integers We Thought We Knew, A.6–A.10, the projected-interval
-- step. https://hexagonmath.org/pdf/2612.04265v1#page=45
-- The equality is the integer form of length(I) + length(J) =
-- length(I ∪ J) + length(I ∩ J) for overlapping closed intervals.
module Arithmetic.ProjectionCut where

open import Data.Integer.Base using (ℤ; _+_; _-_; -_; _≤_; _⊔_; _⊓_; 0ℤ)
open import Data.Integer.Properties
  using ( +-assoc; +-comm; neg-distrib-+; ≤-total; ≤-trans
        ; i≤j⇒i⊔j≡j; i≤j⇒i⊓j≡i; i≥j⇒i⊔j≡i; i≥j⇒i⊓j≡j
        ; i≤i⊔j; i⊓j≤i; i≤j⇒0≤j-i )
open import Data.Sum.Base using (inj₁; inj₂)
open import Relation.Binary.PropositionalEquality as PE
  using (_≡_; refl; cong; cong₂; sym; trans; module ≡-Reasoning)

-- x ⊔ y + x ⊓ y = x + y.
sum-minmax : ∀ x y → (x ⊔ y) + (x ⊓ y) ≡ x + y
sum-minmax x y with ≤-total x y
... | inj₁ x≤y = trans (cong₂ _+_ (i≤j⇒i⊔j≡j x≤y) (i≤j⇒i⊓j≡i x≤y)) (+-comm y x)
... | inj₂ y≤x = trans (cong₂ _+_ (i≥j⇒i⊔j≡i y≤x) (i≥j⇒i⊓j≡j y≤x)) refl

private
  -- (x + y) + (u + v) = (x + v) + (y + u).
  rearrange : ∀ x y u v → ((x + y) + (u + v)) ≡ ((x + v) + (y + u))
  rearrange x y u v = begin
    (x + y) + (u + v) ≡⟨ +-assoc x y (u + v) ⟩
    x + (y + (u + v)) ≡⟨ cong (x +_) (cong (y +_) (+-comm u v)) ⟩
    x + (y + (v + u)) ≡⟨ cong (x +_) (sym (+-assoc y v u)) ⟩
    x + ((y + v) + u) ≡⟨ cong (x +_) (cong₂ _+_ (+-comm y v) refl) ⟩
    x + ((v + y) + u) ≡⟨ cong (x +_) (+-assoc v y u) ⟩
    x + (v + (y + u)) ≡⟨ sym (+-assoc x v (y + u)) ⟩
    (x + v) + (y + u) ∎
    where open ≡-Reasoning

-- Overlapping ordered intervals. `overlap` is max of the left ends ≤ min of
-- the right ends, so the intersection is again an ordered interval.
module Interval (a b c d : ℤ) (a≤b : a ≤ b) (c≤d : c ≤ d)
                 (meets : (a ⊔ c) ≤ (b ⊓ d)) where

  hull-lo = a ⊓ c
  hull-hi = b ⊔ d
  meet-lo = a ⊔ c
  meet-hi = b ⊓ d

  -- The overlap hypothesis is exactly that the intersection is ordered.
  meet-ordered : meet-lo ≤ meet-hi
  meet-ordered = meets

  hull-ordered : hull-lo ≤ hull-hi
  hull-ordered = ≤-trans (≤-trans (i⊓j≤i a c) a≤b) (i≤i⊔j b d)

  -- Both given orders make the two lengths nonnegative. `c≤d` is this one.
  span⁺ : 0ℤ ≤ b - a
  span⁺ = i≤j⇒0≤j-i a≤b

  span⁻ : 0ℤ ≤ d - c
  span⁻ = i≤j⇒0≤j-i c≤d

  length-add :
    (b - a) + (d - c) ≡ (hull-hi - hull-lo) + (meet-hi - meet-lo)
  length-add = begin
    (b + - a) + (d + - c)                         ≡⟨ step-ends ⟩
    (b + d) + (- a + - c)                         ≡⟨ cong ((b + d) +_) (sym (neg-distrib-+ a c)) ⟩
    (b + d) + - (a + c)                           ≡⟨ cong (_+ - (a + c)) (sym (sum-minmax b d)) ⟩
    ((b ⊔ d) + (b ⊓ d)) + - (a + c)               ≡⟨ cong (λ z → ((b ⊔ d) + (b ⊓ d)) + - z) (sym (sum-minmax a c)) ⟩
    ((b ⊔ d) + (b ⊓ d)) + - ((a ⊔ c) + (a ⊓ c))   ≡⟨ cong (((b ⊔ d) + (b ⊓ d)) +_) (neg-distrib-+ (a ⊔ c) (a ⊓ c)) ⟩
    ((b ⊔ d) + (b ⊓ d)) + (- (a ⊔ c) + - (a ⊓ c)) ≡⟨ rearrange (b ⊔ d) (b ⊓ d) (- (a ⊔ c)) (- (a ⊓ c)) ⟩
    (hull-hi + - hull-lo) + (meet-hi + - meet-lo) ∎
    where
    open ≡-Reasoning
    step-ends : (b + - a) + (d + - c) ≡ (b + d) + (- a + - c)
    step-ends = begin
      (b + - a) + (d + - c) ≡⟨ +-assoc b (- a) (d + - c) ⟩
      b + (- a + (d + - c)) ≡⟨ cong (b +_) (sym (+-assoc (- a) d (- c))) ⟩
      b + ((- a + d) + - c) ≡⟨ cong (b +_) (cong₂ _+_ (+-comm (- a) d) refl) ⟩
      b + ((d + - a) + - c) ≡⟨ cong (b +_) (+-assoc d (- a) (- c)) ⟩
      b + (d + (- a + - c)) ≡⟨ sym (+-assoc b d (- a + - c)) ⟩
      (b + d) + (- a + - c) ∎

  -- Supplied projections: the two pieces have the lengths of the intervals,
  -- the hull has the length of the union, and the seam has the length of
  -- the overlap.
  width-add : ∀ piece⁺ piece⁻ hull seam →
    piece⁺ ≡ (b - a) → piece⁻ ≡ (d - c) →
    hull ≡ (hull-hi - hull-lo) → seam ≡ (meet-hi - meet-lo) →
    piece⁺ + piece⁻ ≡ hull + seam
  width-add piece⁺ piece⁻ hull seam e⁺ e⁻ eh es = begin
    piece⁺ + piece⁻                         ≡⟨ cong₂ _+_ e⁺ e⁻ ⟩
    (b - a) + (d - c)                       ≡⟨ length-add ⟩
    (hull-hi - hull-lo) + (meet-hi - meet-lo) ≡⟨ cong₂ _+_ (sym eh) (sym es) ⟩
    hull + seam                             ∎
    where open ≡-Reasoning
