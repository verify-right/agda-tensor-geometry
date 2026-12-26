{-# OPTIONS --safe --without-K #-}
-- Sym^n rate transfer with a constant factor c in the per-term bound F Cᵢ ≤ c·yⁿ.
-- Variant of `Tensor.RateTransferSym` using `Tensor.RateTransferConst`: the term count
-- is a slot count, at most C(n+m, m) ≤ (n+1)^m, and the constant is absorbed.
open import Algebra.Bundles using (CommutativeSemiring)
open import Tensor.AdmissibleFunctional using (AdmissibleFunctional)
import Tensor.Coefficients

module Tensor.RateTransferSymConst (A : AdmissibleFunctional)
  {c ℓ} (R P : CommutativeSemiring c ℓ) (L : Tensor.Coefficients.Laws R P) where

open AdmissibleFunctional A
open import Tensor.CertificateTransfer A
open import Tensor.RateTransferConst A
open import Tensor.Extraction R P L using (slots)
open import Arithmetic.SlotCount R P L using (slots≡choose)
open import Arithmetic.SymCountBound using (count-poly)
open import Data.Nat.Base using (ℕ; suc; _+_; _*_; _≤_; _^_)
open import Data.List.Base using (List; length)
open import Data.List.Relation.Unary.All using (All)
open import Relation.Binary.PropositionalEquality using (subst)

record SlotConstCertificates {K : ℕ → ℕ} (B : ∀ n → Pow (K n)) (m N κ y : ℕ) : Set where
  field
    first : ∀ n → N ≤ n → Term (K n)
    rest  : ∀ n → N ≤ n → List (Term (K n))
    equation : ∀ n (h : N ≤ n) → B n ≈ combine (first n h) (rest n h)
    first-bound : ∀ n (h : N ≤ n) → F (Term.factor (first n h)) ≤ κ * y ^ n
    rest-bound  : ∀ n (h : N ≤ n) → All (λ u → F (Term.factor u) ≤ κ * y ^ n) (rest n h)
    slot-count : ∀ n (h : N ≤ n) → suc (length (rest n h)) ≤ slots m n

toConstCertificates′ : ∀ {K B} {m N κ y : ℕ} → SlotConstCertificates {K} B m N κ y →
  ConstCertificates B m N κ y
toConstCertificates′ {m = m} S = record
  { first = first ; rest = rest ; equation = equation
  ; first-bound = first-bound ; rest-bound = rest-bound
  ; count = λ n h → count-poly m n
      (subst (suc (length (rest n h)) ≤_) (slots≡choose m n) (slot-count n h)) }
  where open SlotConstCertificates S

slot-const-rate-comparison : ∀ {K B m N κ y} → SlotConstCertificates {K} B m N κ y →
  ∀ r N′ → (∀ n → N′ ≤ n → r ^ n ≤ F (B n)) → r ≤ y
slot-const-rate-comparison S = rate-comparison (toConstCertificates′ S)
