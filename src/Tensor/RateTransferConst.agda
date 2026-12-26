{-# OPTIONS --safe --without-K #-}
-- Rate transfer with a constant factor in the per-term bound.
--
-- `Tensor.RateTransfer.Certificates` requires F Cᵢ ≤ yⁿ for every term.  Double blocking
-- (`Tensor.AdmissibleDoubleBlocking`) gives only F Cᵢ ≤ c·yⁿ, where the constant c
-- bounds the block-length overhead ∏ᵢ (1+bound)^{L_i}.  `ConstCertificates` has the
-- bound F Cᵢ ≤ c·yⁿ.
--
-- Results.
--  * `F-bound`:  F Bₙ ≤ p(n)·(c·yⁿ).
--  * `rate-comparison`:  if rⁿ ≤ F Bₙ for n ≥ N′ then r ≤ y.  The constant is absorbed
--    into the polynomial: c·p(n) ≤ (n+1)^c·(n+1)^D = (n+1)^{c+D} for n ≥ 1, because
--    c ≤ (n+1)^c when n ≥ 1 (`const-poly`).  Then
--    `Arithmetic.OverheadElim.overhead-elim-bounded` applies with degree c + D.
--  * `toConstCertificates`: every `Certificates` is a `ConstCertificates` with c = 1.
-- No axiom; no roots or limits.
open import Tensor.AdmissibleFunctional using (AdmissibleFunctional)
module Tensor.RateTransferConst (A : AdmissibleFunctional) where

open AdmissibleFunctional A
open import Tensor.CertificateTransfer A
open import Tensor.RateTransfer A using (dec-bound; mass-bound; Certificates)
open import Arithmetic.OverheadElim using (overhead-elim-bounded)
open import Data.Nat.Base using (ℕ; zero; suc; _+_; _*_; _≤_; _^_; z≤n; s≤s)
open import Data.Nat.Properties
open import Data.List.Base using (List; length)
open import Data.List.Relation.Unary.All using (All) renaming (map to map)
open import Data.Empty using (⊥-elim)
open import Relation.Nullary using (yes; no)
open import Relation.Binary.PropositionalEquality using (sym; trans; cong)

-- A constant is bounded by a power of n+1 with that exponent, once n ≥ 1.
const-poly : ∀ c n → 1 ≤ n → c ≤ suc n ^ c
const-poly zero    n h = z≤n
const-poly (suc c) n h = ≤-trans (s≤s ih) (≤-trans pp (*-monoˡ-≤ (suc n ^ c) (s≤s h)))
  where
  ih = const-poly c n h
  pos : 1 ≤ suc n ^ c
  pos = m^n>0 (suc n) c
  pp : suc (suc n ^ c) ≤ 2 * suc n ^ c
  pp = ≤-trans (+-mono-≤ pos ≤-refl) (≤-reflexive (cong (suc n ^ c +_) (sym (+-identityʳ (suc n ^ c)))))

record ConstCertificates {K : ℕ → ℕ} (B : ∀ n → Pow (K n)) (D N c y : ℕ) : Set where
  field
    first : ∀ n → N ≤ n → Term (K n)
    rest  : ∀ n → N ≤ n → List (Term (K n))
    equation : ∀ n (h : N ≤ n) → B n ≈ combine (first n h) (rest n h)
    first-bound : ∀ n (h : N ≤ n) → F (Term.factor (first n h)) ≤ c * y ^ n
    rest-bound  : ∀ n (h : N ≤ n) → All (λ u → F (Term.factor u) ≤ c * y ^ n) (rest n h)
    count : ∀ n (h : N ≤ n) → suc (length (rest n h)) ≤ suc n ^ D

-- Constant 1 recovers `Certificates`.
toConstCertificates : ∀ {K B D N y} → Certificates {K} B D N y → ConstCertificates B D N 1 y
toConstCertificates C = record
  { first = first ; rest = rest ; equation = equation
  ; first-bound = λ n h → ≤-trans (first-bound n h) (≤-reflexive (sym (+-identityʳ _)))
  ; rest-bound = λ n h → map (λ b → ≤-trans b (≤-reflexive (sym (+-identityʳ _)))) (rest-bound n h)
  ; count = count }
  where open Certificates C

module _ {K : ℕ → ℕ} {B : ∀ n → Pow (K n)} {D N c y : ℕ} (C : ConstCertificates B D N c y) where
  open ConstCertificates C

  F-bound : ∀ n (h : N ≤ n) → F (B n) ≤ suc (length (rest n h)) * (c * y ^ n)
  F-bound n h = ≤-trans (dec-bound (dec-list (first n h) (rest n h) (equation n h)))
    (mass-bound (c * y ^ n) (first n h) (rest n h) (first-bound n h) (rest-bound n h))

  rate-comparison : ∀ r N′ → (∀ n → N′ ≤ n → r ^ n ≤ F (B n)) → r ≤ y
  rate-comparison r N′ lower =
    overhead-elim-bounded (c + D) M (λ n → c * p n) r y bd cleared
    where
    M = suc (N + N′)
    p : ℕ → ℕ
    p n with N ≤? n
    ... | yes h = suc (length (rest n h))
    ... | no _  = 0
    N≤ : ∀ {n} → M ≤ n → N ≤ n
    N≤ le = ≤-trans (≤-trans (m≤m+n N N′) (n≤1+n _)) le
    N′≤ : ∀ {n} → M ≤ n → N′ ≤ n
    N′≤ le = ≤-trans (≤-trans (m≤n+m N′ N) (n≤1+n _)) le
    1≤ : ∀ {n} → M ≤ n → 1 ≤ n
    1≤ le = ≤-trans (s≤s z≤n) le
    bd : ∀ n → M ≤ n → c * p n ≤ suc n ^ (c + D)
    bd n le with N ≤? n
    ... | yes h = ≤-trans (*-mono-≤ (const-poly c n (1≤ le)) (count n h))
                          (≤-reflexive (sym (^-distribˡ-+-* (suc n) c D)))
    ... | no ¬h = ⊥-elim (¬h (N≤ le))
    cleared : ∀ n → M ≤ n → r ^ n ≤ c * p n * y ^ n
    cleared n le with N ≤? n
    ... | yes h = ≤-trans (lower n (N′≤ le))
                    (≤-trans (F-bound n h)
                      (≤-reflexive (sym (trans (cong (_* y ^ n) (*-comm c (suc (length (rest n h)))))
                                               (*-assoc (suc (length (rest n h))) c (y ^ n))))))
    ... | no ¬h = ⊥-elim (¬h (N≤ le))
