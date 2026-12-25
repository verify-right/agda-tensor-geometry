{-# OPTIONS --safe --without-K #-}
module Arithmetic.FermionRatioTwoSided where

-- Two-sided cleared ratio and cubic channel overhead (C2 report §6, §7(f)(3)).
--
--   ratio-two-sided : with X = ⌊p²H/q²⌋ and H ≥ max (H₀ p q e f s) (H₀ᴸ p q f C s),
--       Dstar X ^ (q f) ≤ Dstar H ^ (p f + e)   and   Dstar H ^ C ≤ Dstar X ^ (q f),
--     where C + e = p f, f + g = s e (g > 0), q s e = p f + g′.
--   cube-overhead   : 16 (3W)² ≤ r → H ≤ r² → ((H+1)³)^W ≤ 2^r.
--   channel-bound   : P ≤ Dstar K → ((H+1)³ P)^W ≤ 2^r · Dstar K ^ W.
--   channel-ratio   : P ≤ Dstar X, X = ⌊p²H/q²⌋ ⇒ ((H+1)³ P)^(q f) ≤ 2^r · Dstar H ^ (p f + e).

open import Arithmetic.FermionRatio using (ratio-upper-floor; H₀)
open import Arithmetic.FermionRatioLower using (ratio-lower-floor; H₀ᴸ)
open import Arithmetic.FermionModeMonotone using (Dstar)
open import Arithmetic.PolyAbsorb using (overhead-absorb)
open import Data.Nat.Base using (ℕ; _+_; _*_; _^_; _≤_; _<_; _⊔_; NonZero)
open import Data.Nat.Properties
open import Data.Nat.DivMod using (_/_)
open import Data.Product.Base using (_×_; _,_)
open import Relation.Binary.PropositionalEquality using (_≡_)

ratio-two-sided : ∀ p q e f C s g g′ H → {{_ : NonZero (q * q)}} →
  0 < p → 0 < q → 0 < s → 0 < g → 0 < e → f + g ≡ s * e → C + e ≡ p * f → q * s * e ≡ p * f + g′ →
  H₀ p q e f s ⊔ H₀ᴸ p q f C s ≤ H →
  (Dstar ((p * p * H) / (q * q)) ^ (q * f) ≤ Dstar H ^ (p * f + e))
  × (Dstar H ^ C ≤ Dstar ((p * p * H) / (q * q)) ^ (q * f))
ratio-two-sided p q e f C s g g′ H 0<p 0<q 0<s 0<g 0<e h0 h1 h2 thr =
  ratio-upper-floor p q e f s g H 0<p 0<q 0<s 0<g h0 (≤-trans (m≤m⊔n _ _) thr)
  , ratio-lower-floor p q e f C s g′ H 0<p 0<q 0<s 0<e h1 h2 (≤-trans (m≤n⊔m _ _) thr)

cube-overhead : ∀ W r H → 16 * ((3 * W) * (3 * W)) ≤ r → H ≤ r * r → ((H + 1) ^ 3) ^ W ≤ 2 ^ r
cube-overhead W r H thr H≤ =
  ≤-trans (≤-reflexive (^-*-assoc (H + 1) 3 W)) (overhead-absorb (3 * W) r H thr H≤)

channel-bound : ∀ W r H P K → 16 * ((3 * W) * (3 * W)) ≤ r → H ≤ r * r → P ≤ Dstar K →
  ((H + 1) ^ 3 * P) ^ W ≤ 2 ^ r * Dstar K ^ W
channel-bound W r H P K thr H≤ P≤ =
  ≤-trans (≤-reflexive (^-distribʳ-* W ((H + 1) ^ 3) P))
    (*-mono-≤ (cube-overhead W r H thr H≤) (^-monoˡ-≤ W P≤))

-- Cubic channels against the ratio theorem: exponent W = q f.
channel-ratio : ∀ p q e f C s g g′ H r P → {{_ : NonZero (q * q)}} →
  0 < p → 0 < q → 0 < s → 0 < g → 0 < e → f + g ≡ s * e → C + e ≡ p * f → q * s * e ≡ p * f + g′ →
  H₀ p q e f s ⊔ H₀ᴸ p q f C s ≤ H →
  16 * ((3 * (q * f)) * (3 * (q * f))) ≤ r → H ≤ r * r → P ≤ Dstar ((p * p * H) / (q * q)) →
  ((H + 1) ^ 3 * P) ^ (q * f) ≤ 2 ^ r * Dstar H ^ (p * f + e)
channel-ratio p q e f C s g g′ H r P 0<p 0<q 0<s 0<g 0<e h0 h1 h2 thr thr′ H≤ P≤ =
  ≤-trans (channel-bound (q * f) r H P ((p * p * H) / (q * q)) thr′ H≤ P≤)
    (*-monoʳ-≤ (2 ^ r) (Data.Product.Base.proj₁ (ratio-two-sided p q e f C s g g′ H 0<p 0<q 0<s 0<g 0<e h0 h1 h2 thr)))
