{-# OPTIONS --safe --without-K #-}
-- Rate transfer for certificate families whose term count is a slot count.
--
-- A decomposition of Bₙ into Sym^n-type terms has at most slots m n terms, where m + 1
-- is the dimension of the ambient space (`Tensor.Extraction.slots`).  By
-- `Arithmetic.SlotCount.slots≡choose` this is C(n + m, m), and by
-- `Arithmetic.SymCountBound.choose-poly` it is at most (n + 1)^m.  Hence the term count
-- of such a family is polynomial of degree D = m, and `Tensor.RateTransfer.rate-comparison`
-- applies with that D.  Existence of the decompositions and the per-term bounds
-- F Cᵢ ≤ yⁿ remain hypotheses (fields of `SlotCertificates`).
open import Algebra.Bundles using (CommutativeSemiring)
open import Tensor.AdmissibleFunctional using (AdmissibleFunctional)
import Tensor.Coefficients

module Tensor.RateTransferSym (A : AdmissibleFunctional)
  {c ℓ} (R P : CommutativeSemiring c ℓ) (L : Tensor.Coefficients.Laws R P) where

open AdmissibleFunctional A
open import Tensor.CertificateTransfer A
open import Tensor.RateTransfer A
open import Tensor.Extraction R P L using (slots)
open import Arithmetic.SlotCount R P L using (slots≡choose)
open import Arithmetic.SymCountBound using (count-poly)
open import Data.Nat.Base using (ℕ; suc; _+_; _≤_; _^_)
open import Data.List.Base using (List; length)
open import Data.List.Relation.Unary.All using (All)
open import Relation.Binary.PropositionalEquality using (subst)

-- Certificates with the term-count hypothesis stated as a slot count.
record SlotCertificates {K : ℕ → ℕ} (B : ∀ n → Pow (K n)) (m N y : ℕ) : Set where
  field
    first : ∀ n → N ≤ n → Term (K n)
    rest  : ∀ n → N ≤ n → List (Term (K n))
    equation : ∀ n (h : N ≤ n) → B n ≈ combine (first n h) (rest n h)
    first-bound : ∀ n (h : N ≤ n) → F (Term.factor (first n h)) ≤ y ^ n
    rest-bound  : ∀ n (h : N ≤ n) → All (λ u → F (Term.factor u) ≤ y ^ n) (rest n h)
    slot-count : ∀ n (h : N ≤ n) → suc (length (rest n h)) ≤ slots m n

-- The polynomial-overhead form, with D = m.
toCertificates : ∀ {K B} {m N y : ℕ} → SlotCertificates {K} B m N y → Certificates B m N y
toCertificates {m = m} S = record
  { first = first ; rest = rest ; equation = equation
  ; first-bound = first-bound ; rest-bound = rest-bound
  ; count = λ n h → count-poly m n
      (subst (suc (length (rest n h)) ≤_) (slots≡choose m n) (slot-count n h)) }
  where open SlotCertificates S

-- Rate comparison for slot-count families.
slot-rate-comparison : ∀ {K B m N y} → SlotCertificates {K} B m N y →
  ∀ r N′ → (∀ n → N′ ≤ n → r ^ n ≤ F (B n)) → r ≤ y
slot-rate-comparison S = rate-comparison (toCertificates S)
