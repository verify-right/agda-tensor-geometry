{-# OPTIONS --safe --without-K #-}
-- Weakening a two-error split to a coarser denominator.
--
-- `Integer.TwoError.Split d Y` records a rational approximation of an integer matrix Y at
-- denominator d: a coarse matrix A, a corrected matrix C with d ∣ (C - A), the derived gap
-- G = C - A and the derived residual L = Y - C. If e divides d, every multiple of d is also a
-- multiple of e, so the same A, C witness a split of Y at denominator e:
--   weaken : e ∣ d → Split d Y → Split e Y
-- G, L and the accuracy predicate Within depend only on A, C and Y, not on d, so they are
-- unchanged (definitionally) by weaken. `Integer.TwoError.Dyadic b q` is `Split` at denominator
-- 2^(b + q + 1); increasing the precision index q increases that exponent, so Dyadic b q′
-- weakens to Dyadic b q whenever q ≤ q′:
--   dyadic-weaken : q ≤ q′ → Dyadic b q′ Y → Dyadic b q Y
module Arithmetic.SplitWeaken where

open import Algebra.Bundles using (CommutativeRing)
open import Data.Nat.Base as N using (ℕ; _≤_)
import Data.Nat.Properties as NP
open import Data.Nat.Divisibility using () renaming (divides to ℕdivides)
open import Data.Integer.Base using (ℤ; +_)
import Data.Integer.Properties as Z
open import Data.Integer.Divisibility.Signed using (_∣_; ∣-trans; ∣ᵤ⇒∣)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong; sym; trans)

private R = CommutativeRing.commutativeSemiring Z.+-*-commutativeRing

open import Matrix.Kronecker R using (Matrix)
open import Integer.TwoError using (Split; split; Dyadic)

open Split

-- Transport a split to a denominator e dividing the original denominator d, keeping the same
-- approximation A, C. The multiple witness composes by transitivity of divisibility.
weaken : ∀ {m n d e} {Y : Matrix m n} → e ∣ d → Split d Y → Split e Y
weaken {e = e} e∣d P = split (A P) (C P) (λ i j → ∣-trans e∣d (multiple P i j))

-- G = C - A is built from the same A, C in both splits, so it is unchanged.
G-weaken : ∀ {m n d e} {Y : Matrix m n} (e∣d : e ∣ d) (P : Split d Y) i j →
  G (weaken e∣d P) i j ≡ G P i j
G-weaken e∣d P i j = refl

-- L = Y - C is built from the same C and the same Y, so it is unchanged.
L-weaken : ∀ {m n d e} {Y : Matrix m n} (e∣d : e ∣ d) (P : Split d Y) i j →
  L (weaken e∣d P) i j ≡ L P i j
L-weaken e∣d P i j = refl

-- Within u v quantifies only over L and Y, which are unchanged by weaken; the tolerance
-- predicate is the same Set before and after weakening, in either direction.
Within-weaken : ∀ {m n d e} {Y : Matrix m n} (e∣d : e ∣ d) (P : Split d Y) u v →
  Within (weaken e∣d P) u v ≡ Within P u v
Within-weaken e∣d P u v = refl

-- Powers of two are monotone under divisibility along their exponent: if q ≤ q′ then
-- 2^q′ = 2^q * 2^(q′ ∸ q), exhibiting 2^q as a divisor.
private
  pow2-mono-∣ : ∀ {q q'} → q ≤ q' → (+ (2 N.^ q)) ∣ (+ (2 N.^ q'))
  pow2-mono-∣ {q} {q'} q≤q' = ∣ᵤ⇒∣ (ℕdivides (2 N.^ k) lemma)
    where
    k = q' N.∸ q
    lemma : 2 N.^ q' ≡ 2 N.^ k N.* 2 N.^ q
    lemma = trans
      (cong (2 N.^_) (sym (NP.m+[n∸m]≡n q≤q')))
      (trans (NP.^-distribˡ-+-* 2 q k) (NP.*-comm (2 N.^ q) (2 N.^ k)))

-- Increasing the precision index q increases the Dyadic denominator exponent b + suc q, so a
-- split at precision q′ weakens to a split at any coarser precision q ≤ q′, at the same b.
dyadic-weaken : ∀ {m n b q q'} {Y : Matrix m n} → q ≤ q' → Dyadic b q' Y → Dyadic b q Y
dyadic-weaken {b = b} {q} {q'} q≤q' P = weaken (pow2-mono-∣ (NP.+-monoʳ-≤ b (N.s≤s q≤q'))) P
