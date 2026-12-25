{-# OPTIONS --safe --without-K #-}
open import Algebra.Bundles using (CommutativeRing)
open import Data.Nat.Base using (ℕ)
open import Data.Integer.Base using (ℤ)

-- Polynomial-overhead packaging of the finite shifted crossing (C2 report §7(f)(3), X9).
--
-- Fix the ratio data of `FermionRatioTwoSided` (p q e f C sh g g′ with f + g = sh e, C + e = p f,
-- q sh e = p f + g′), a label bound H ≥ H₀ ⊔ H₀ᴸ, X = ⌊p²H/q²⌋, and r with 16 (3 q f)² ≤ r, H ≤ r².
-- If the shifted energy bounds E+H+2s = bP and E+H−2s = bQ are nonnegative and at most X, then
-- the channel counts (H+1)³P and (H+1)³Q of `finite-shifted-crossing` satisfy
--
--     ((H+1)³ P)^(q f) ≤ 2^r · Dstar H ^ (p f + e),    ((H+1)³ Q)^(q f) ≤ 2^r · Dstar H ^ (p f + e).
--
-- Steps: P = D n bP (`length-enumℤ`), D n bP ≤ Dstar bP (`D-mono-n`, `D-saturated`) ≤ Dstar X
-- (`Dstar-mono`), then `channel-ratio`.  Proved correctness only; no field or rank assumption.
module Arithmetic.FermionShiftedRank {c ℓ} (R : CommutativeRing c ℓ) {n : ℕ} (H E : ℕ) (s : ℤ) where

open import Arithmetic.FermionShiftedFactors R {n} H E s using (length-enumℤ; finite-shifted-crossing; ShiftedFlattening)
open import Arithmetic.FermionPairedData R {n} H E s using (P; Q; xsP; xsM)
open import Arithmetic.FermionModes using (ι)
open import Arithmetic.FermionStateCount using (D)
open import Arithmetic.FermionModeMonotone using (Dstar; D-mono-n; Dstar-mono)
open import Arithmetic.FermionModeSaturation using (D-saturated)
open import Arithmetic.FermionRatio using (H₀)
open import Arithmetic.FermionRatioLower using (H₀ᴸ)
open import Arithmetic.FermionRatioTwoSided using (channel-ratio)
open import Arithmetic.FermionCoefficientIdentity n using (Crossing; enumℤ)
open import Data.Nat.Base as ℕ using (_+_; _*_; _^_; _≤_; _<_; _⊔_; NonZero; suc)
open import Data.Nat.DivMod using (_/_)
open import Data.Nat.Properties using (≤-trans; ≤-reflexive; ≤-total)
open import Data.Integer.Base as ℤ using (+_)
open import Data.List.Base using (length)
open import Data.Product.Base using (_×_; _,_)
open import Data.Sum.Base using (inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_)

-- A state count at energy bound b is at most Dstar b, for any number of modes.
D≤Dstar : ∀ m b → D m b ≤ Dstar b
D≤Dstar m b with ≤-total m (suc b)
... | inj₁ m≤ = D-mono-n b m≤
... | inj₂ b<m = D-saturated b<m

-- A channel count at nonnegative bound b ≤ X is at most Dstar X.
count≤Dstar : ∀ {B b} X → B ≡ + b → b ≤ X → length (enumℤ B) ≤ Dstar X
count≤Dstar {B} {b} X eq b≤X =
  ≤-trans (≤-reflexive (length-enumℤ eq)) (≤-trans (D≤Dstar n b) (Dstar-mono b≤X))

-- Both channel counts of `finite-shifted-crossing` obey the ratio bound.
shifted-rank-bound : ∀ p q e f C sg g g′ r bP bQ → {{_ : NonZero (q * q)}} →
  0 < p → 0 < q → 0 < sg → 0 < g → 0 < e → f + g ≡ sg * e → C + e ≡ p * f → q * sg * e ≡ p * f + g′ →
  H₀ p q e f sg ⊔ H₀ᴸ p q f C sg ≤ H →
  16 * ((3 * (q * f)) * (3 * (q * f))) ≤ r → H ≤ r * r →
  ι E ℤ.+ ι H ℤ.+ (ι 2 ℤ.* s) ≡ + bP → ι E ℤ.+ ι H ℤ.- (ι 2 ℤ.* s) ≡ + bQ →
  bP ≤ (p * p * H) / (q * q) → bQ ≤ (p * p * H) / (q * q) →
  (((H + 1) ^ 3 * P) ^ (q * f) ≤ 2 ^ r * Dstar H ^ (p * f + e))
  × (((H + 1) ^ 3 * Q) ^ (q * f) ≤ 2 ^ r * Dstar H ^ (p * f + e))
shifted-rank-bound p q e f C sg g g′ r bP bQ 0<p 0<q 0<sg 0<g 0<e h0 h1 h2 thr thr′ H≤ eqP eqQ P≤ Q≤ =
  channel-ratio p q e f C sg g g′ H r P 0<p 0<q 0<sg 0<g 0<e h0 h1 h2 thr thr′ H≤
    (count≤Dstar ((p * p * H) / (q * q)) eqP P≤)
  , channel-ratio p q e f C sg g g′ H r Q 0<p 0<q 0<sg 0<g 0<e h0 h1 h2 thr thr′ H≤
    (count≤Dstar ((p * p * H) / (q * q)) eqQ Q≤)
