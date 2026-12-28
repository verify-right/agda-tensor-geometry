{-# OPTIONS --safe --without-K #-}
-- Double blocking: per-term bounds for word tensors from block-length rate bounds.
--
-- Problem.  A certificate term of `Tensor.RateTransferSym.SlotCertificates` is a product
-- C = S_{w₁} ⊗ … ⊗ S_{wₙ} of rank-one-slot tensors S_i : Pow 1 along a word w over the
-- letters i < m.  The rate statement for each S_i is known only at one block length
-- L_i:  F(S_i^{⊗L_i}) ≤ X_i.
--
-- Related argument in Christandl et al., Theorem 2.2, https://arxiv.org/abs/2411.15789v2.
-- 1. Sort the word by letter.  `Tensor.AdmissibleRegrouping2.word-bound` gives
--    F(C) ≤ ∏ᵢ F(S_i^{⊗ kᵢ}), kᵢ = number of occurrences of i.
-- 2. Write kᵢ = qᵢ·L_i + rᵢ with rᵢ ≤ L_i.  `Tensor.AdmissibleRateBound2.rate-bound` gives
--    F(S_i^{⊗ kᵢ}) ≤ X_i^{qᵢ}·(1+bound)^{L_i}.
--
-- Results, for a `Regrouping∼ Rg`:
--  * `word-rate-bound`   F(∏ map S w) ≤ ∏ᵢ X_i^{qᵢ}·(1+bound)^{L_i};
--  * `Blocked`, `first-bound`, `rest-bound`   the fields of `Certificates` and
--    `SlotCertificates` for terms that are such word products, from one explicit
--    arithmetic hypothesis `budget` (the product of the bounds is at most yⁿ).
--
-- Not derived.  Values are in ℕ and `(1+bound)^{L_i}` is a constant overhead, so a bound
-- F(C) ≤ yⁿ with the exact yⁿ does not follow from F(S_i^{⊗L_i}) ≤ X_i alone: it needs
-- `budget`.  Existence of the words, of X_i, qᵢ, rᵢ and of the decomposition of Bₙ stay
-- hypotheses; for flattening rank `Rg = flatteningRegrouping`
-- (`Tensor.AdmissibleFlatteningPerm`).
open import Tensor.AdmissibleFunctional using (AdmissibleFunctional)
module Tensor.AdmissibleDoubleBlocking (A : AdmissibleFunctional) where

open AdmissibleFunctional A
open import Tensor.AdmissibleRegrouping2 A using (Regrouping∼; prod; blocks; word-bound)
open import Tensor.AdmissibleRateBound2 A using (Pw; Pw-cong; rate-bound)
open import Tensor.BlockSort using (counts)
open import Tensor.CertificateTransfer A using (Term)
open import Data.Nat.Base using (ℕ; zero; suc; _+_; _*_; _^_; _≤_)
open import Data.Nat.Properties using (≤-refl; ≤-trans; ≤-reflexive; *-mono-≤)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.List.Base using (List; map; length)
open import Data.List.Relation.Unary.All using (All) renaming (map to map′)
open import Function.Base using (_∘_)
open import Relation.Binary.PropositionalEquality using (_≡_)

-- Product of a family of numbers indexed by letters (same shape as `blocks`).
prodFin : ∀ {m} → (Fin m → ℕ) → ℕ
prodFin {zero}  g = 1
prodFin {suc m} g = g zero * prodFin (g ∘ suc)

blocks-mono : ∀ {m} (Rg : Regrouping∼) (S : Fin m → Pow 1) (c : Fin m → ℕ) (g : Fin m → ℕ) →
  (∀ i → Pw Rg (S i) (c i) ≤ g i) → blocks Rg S c ≤ prodFin g
blocks-mono {zero}  Rg S c g h = ≤-refl
blocks-mono {suc m} Rg S c g h =
  *-mono-≤ (h zero) (blocks-mono Rg (S ∘ suc) (c ∘ suc) (g ∘ suc) (h ∘ suc))

module _ (Rg : Regrouping∼) {m : ℕ} (S : Fin m → Pow 1)
         (L X q r : Fin m → ℕ) where

  -- The bound for one letter, with overhead.
  letter-bound : Fin m → ℕ
  letter-bound i = X i ^ q i * suc bound ^ L i

  -- A word whose letter counts are kᵢ = qᵢ·L_i + rᵢ, with F(S_i^{⊗L_i}) ≤ X_i.
  word-rate-bound : (w : List (Fin m)) →
    (∀ i → Pw Rg (S i) (L i) ≤ X i) → (∀ i → r i ≤ L i) →
    (∀ i → counts w i ≡ q i * L i + r i) →
    F (prod Rg (map S w)) ≤ prodFin letter-bound
  word-rate-bound w hX hr hc =
    ≤-trans (word-bound Rg S w)
            (blocks-mono Rg S (counts w) letter-bound
              (λ i → ≤-trans (≤-reflexive (Pw-cong Rg (S i) (hc i)))
                             (rate-bound Rg (S i) (hX i) (q i) (hr i))))

  -- A certificate term that is a bounded word product, with its budget.
  record Blocked {k} (t : Term k) (y n : ℕ) : Set where
    field
      word   : List (Fin m)
      factor≤ : F (Term.factor t) ≤ F (prod Rg (map S word))
      hX     : ∀ i → Pw Rg (S i) (L i) ≤ X i
      hr     : ∀ i → r i ≤ L i
      hc     : ∀ i → counts word i ≡ q i * L i + r i
      budget : prodFin letter-bound ≤ y ^ n

  -- The per-term bound of `Certificates.first-bound`.
  first-bound : ∀ {k} {t : Term k} {y n} → Blocked t y n → F (Term.factor t) ≤ y ^ n
  first-bound b = ≤-trans factor≤ (≤-trans (word-rate-bound word hX hr hc) budget)
    where open Blocked b

  -- The bound for every term of a list, as in `Certificates.rest-bound`.
  rest-bound : ∀ {k y n} {ts : List (Term k)} →
    All (λ t → Blocked t y n) ts → All (λ u → F (Term.factor u) ≤ y ^ n) ts
  rest-bound = map′ first-bound
