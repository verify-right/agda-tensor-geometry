{-# OPTIONS --safe --without-K #-}
-- Halving of bias: arithmetic of zero counts.
--
-- Z is the number of zeros of a multilinear map among N points. The bias is Z/N.
-- `Halves ZR ZT N` says bias(R)² ≥ bias(T), cleared of denominators: ZT·N ≤ ZR·ZR.
-- `ARankLE q N Z a b` says analytic rank ≤ a/b, i.e. bias ≥ q^(-a/b), cleared:
-- N^b ≤ q^a · Z^b. No logarithms, division or infinity are used.
-- Source: Janzer, "Polynomial bound for the partition rank vs the analytic rank of tensors"
-- and Lovett, "The analytic rank of tensors and its applications", where B(R)² ≥ B(T)
-- is the squared-bias step. Here only the arithmetic is proved.
module Tensor.BiasHalving where

open import Data.Nat.Base using (ℕ; _+_; _*_; _^_; _≤_; _<_; suc; z≤n; s≤s)
open import Data.Nat.Properties
open import Data.Empty using (⊥-elim)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong; cong₂; sym; trans; subst)
open import Relation.Nullary using (¬_; yes; no)

Halves : (ZR ZT N : ℕ) → Set
Halves ZR ZT N = ZT * N ≤ ZR * ZR

ARankLE : (q N Z a b : ℕ) → Set
ARankLE q N Z a b = N ^ b ≤ q ^ a * Z ^ b

-- A bias bound for T with doubled denominator transfers to R.
halving : ∀ {q N ZR ZT a b} → Halves ZR ZT N → ARankLE q N ZT a b → ARankLE q N ZR a (b + b)
halving {q} {N} {ZR} {ZT} {a} {b} h r = ≤-trans step₁ (≤-trans step₂ step₃)
  where
  step₁ : N ^ (b + b) ≤ (q ^ a * ZT ^ b) * N ^ b
  step₁ = subst (_≤ (q ^ a * ZT ^ b) * N ^ b) (sym (^-distribˡ-+-* N b b)) (*-monoˡ-≤ (N ^ b) r)
  step₂ : (q ^ a * ZT ^ b) * N ^ b ≤ q ^ a * (ZR * ZR) ^ b
  step₂ = ≤-trans (≤-reflexive (*-assoc (q ^ a) (ZT ^ b) (N ^ b)))
            (*-monoʳ-≤ (q ^ a) (≤-trans (≤-reflexive (sym (^-distribʳ-* b ZT N))) (^-monoˡ-≤ b h)))
  step₃ : q ^ a * (ZR * ZR) ^ b ≤ q ^ a * ZR ^ (b + b)
  step₃ = ≤-reflexive (cong (q ^ a *_) (trans (^-distribʳ-* b ZR ZR) (sym (^-distribˡ-+-* ZR b b))))

-- If the bias of T is positive and below 1, and bias(R)² ≥ bias(T), then R has strictly larger bias.
halves-strict : ∀ {ZR t N} → suc t < N → Halves ZR (suc t) N → suc t < ZR
halves-strict {ZR} {t} {N} lt h with suc t <? ZR
... | yes p = p
... | no ¬p = ⊥-elim (<⇒≱ (*-monoʳ-< (suc t) lt) (≤-trans h (≤-trans (*-mono-≤ r r) ≤-refl)))
  where
  r : ZR ≤ suc t
  r = ≮⇒≥ ¬p
