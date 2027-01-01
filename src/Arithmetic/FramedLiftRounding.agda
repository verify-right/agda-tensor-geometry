{-# OPTIONS --safe --without-K #-}
-- Rounding rational row weights to the 2-power grid of `FramedLiftResponse`.
--
-- Row weights are rationals ω_j = p_j/q ≥ 1 with a common denominator q = suc q′ (ω_j stands for e^{−h_j}). The
-- grid exponent u_j = ⌊log₂ ⌊p_j/q⌋⌋ satisfies
--     q·2^{u_j} ≤ p_j < q·2^{u_j+1}                  (`below`, `above`),
-- i.e. 2^{u_j} ≤ ω_j < 2·2^{u_j}: rounding loses less than one factor 2 (one step log 2 of h_j) per row.
-- `columns-from`: the rational column condition (Σ_j |v_ji|·ω_j)^L ≤ 2^{c i}, written over ℕ as
--     (Σ_j |v_ji|·p_j)^L ≤ 2^{c i}·q^L,
-- implies the hypothesis `Columns` of `FramedLiftResponse.Lift.Budgeted` at the rounded exponents, with the same c.
-- Only natural-number arithmetic is used.
module Arithmetic.FramedLiftRounding where

open import Data.Nat.Base as ℕ using (ℕ; suc; _^_; _≤_; _<_; _*_; _+_; >-nonZero)
import Data.Nat.Properties as NP
open import Data.Nat.DivMod using (_/_; _%_; m/n*n≤m; m≥n⇒m/n>0; m≡m%n+[m/n]*n; m%n<n)
open import Data.Nat.Logarithm using (⌊log₂_⌋; ⌊log₂⌋-mono-≤; ⌊log₂[2^n]⌋≡n; 2^⌊log₂n⌋≤n)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Integer.Base as Z using (ℤ; ∣_∣; +_)
import Data.Integer.Properties as IP
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; subst)
open import Algebra.Bundles using (CommutativeRing)
open import Matrix.Base (CommutativeRing.semiring IP.+-*-commutativeRing) using (Matrix)
open import Arithmetic.MinorProductBound using (sumN; sumN-mono)

private
  scale-sum : ∀ {n} (q : ℕ) (f : Fin n → ℕ) → q * sumN f ≡ sumN (λ i → q * f i)
  scale-sum {ℕ.zero} q f = NP.*-zeroʳ q
  scale-sum {suc n} q f = trans (NP.*-distribˡ-+ q (f zero) _) (cong (λ z → q * f zero + z) (scale-sum q (λ i → f (suc i))))

module _ {r m : ℕ} (V : Matrix r m) (q′ : ℕ) (p : Fin r → ℕ) (ge : ∀ j → suc q′ ≤ p j) where

  q : ℕ
  q = suc q′

  u : Fin r → ℕ
  u j = ⌊log₂ (p j / q) ⌋

  below : ∀ j → q * 2 ^ u j ≤ p j
  below j = NP.≤-trans (NP.*-monoʳ-≤ q pow) (NP.≤-trans (NP.≤-reflexive (NP.*-comm q (p j / q))) (m/n*n≤m (p j) q))
    where
    pow : 2 ^ u j ≤ p j / q
    pow = 2^⌊log₂n⌋≤n (p j / q) {{>-nonZero (m≥n⇒m/n>0 (ge j))}}

  above : ∀ j → p j < q * 2 ^ suc (u j)
  above j = NP.<-≤-trans lt (NP.≤-trans (NP.*-monoˡ-≤ q quot) (NP.≤-reflexive (NP.*-comm (2 ^ suc (u j)) q)))
    where
    quot : suc (p j / q) ≤ 2 ^ suc (u j)
    quot = NP.≰⇒> (λ le → NP.1+n≰n (subst₂′ (⌊log₂⌋-mono-≤ le)))
      where
      subst₂′ : ⌊log₂ (2 ^ suc (u j)) ⌋ ≤ u j → suc (u j) ≤ u j
      subst₂′ = subst (_≤ u j) (⌊log₂[2^n]⌋≡n (suc (u j)))
    lt : p j < suc (p j / q) * q
    lt = subst (_< suc (p j / q) * q) (sym (m≡m%n+[m/n]*n (p j) q)) (NP.+-monoˡ-< ((p j / q) * q) (m%n<n (p j) q))

  columns-from : (L : ℕ) (c : Fin m → ℕ) →
    (∀ i → sumN (λ j → ∣ V j i ∣ * p j) ^ L ≤ 2 ^ c i * q ^ L) →
    ∀ i → sumN (λ j → ∣ V j i Z.* + (2 ^ u j) ∣) ^ L ≤ 2 ^ c i
  columns-from L c hyp i = NP.*-cancelʳ-≤ _ _ (q ^ L) {{NP.m^n≢0 q L}}
    (NP.≤-trans (NP.≤-reflexive (trans (NP.*-comm (S ^ L) (q ^ L)) (sym (NP.^-distribʳ-* L q S))))
      (NP.≤-trans (NP.^-monoˡ-≤ L qS) (hyp i)))
    where
    S = sumN (λ j → ∣ V j i Z.* + (2 ^ u j) ∣)
    term : ∀ j → q * ∣ V j i Z.* + (2 ^ u j) ∣ ≤ ∣ V j i ∣ * p j
    term j = NP.≤-trans (NP.≤-reflexive (trans (cong (q *_) (IP.abs-* (V j i) (+ (2 ^ u j))))
        (trans (sym (NP.*-assoc q ∣ V j i ∣ (2 ^ u j))) (trans (cong (_* 2 ^ u j) (NP.*-comm q ∣ V j i ∣))
          (NP.*-assoc ∣ V j i ∣ q (2 ^ u j))))))
      (NP.*-monoʳ-≤ ∣ V j i ∣ (below j))
    qS : q * S ≤ sumN (λ j → ∣ V j i ∣ * p j)
    qS = NP.≤-trans (NP.≤-reflexive (scale-sum q (λ j → ∣ V j i Z.* + (2 ^ u j) ∣))) (sumN-mono {f = λ j → q * ∣ V j i Z.* + (2 ^ u j) ∣} term)
