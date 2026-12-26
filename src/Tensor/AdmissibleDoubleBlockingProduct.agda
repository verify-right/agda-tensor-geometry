{-# OPTIONS --safe --without-K #-}
-- The budget of `Tensor.AdmissibleDoubleBlockingConst.CBlocked` from a rate comparison.
--
-- `CBlocked` has the field  budget : ∏ᵢ X_i^{qᵢ}·(1+bound)^{L_i} ≤ κ·yⁿ.
-- Take κ = ∏ᵢ (1+bound)^{L_i}, which does not depend on n.  By
-- `Arithmetic.FinProductPower.product-bound-const` the budget holds when
--   * X_i ≤ y^{L_i}  for all i   (rate comparison of X_i = F(S_i^{⊗L_i}) with y),
--   * 1 ≤ y, and
--   * Σᵢ L_i·qᵢ ≤ n.
-- The last condition follows from the word decomposition: counts w i = qᵢ·L_i + rᵢ and
-- Σᵢ counts w i = length w (`sum-counts`), so it holds when length w ≤ n.
--
-- `mkCBlocked` assembles a `CBlocked` from the word, the decomposition, the rate
-- comparison and `factor≤`.  Not derived here: existence of the word and of X_i, qᵢ, rᵢ
-- for the terms of Bₙ, and `factor≤` (compare Term.factor t with prod (map S word)).
open import Tensor.AdmissibleFunctional using (AdmissibleFunctional)
module Tensor.AdmissibleDoubleBlockingProduct (A : AdmissibleFunctional) where

open AdmissibleFunctional A
open import Tensor.AdmissibleRegrouping2 A using (Regrouping∼; prod)
open import Tensor.AdmissibleRateBound2 A using (Pw)
open import Tensor.AdmissibleDoubleBlocking A using (prodFin; letter-bound)
open import Tensor.AdmissibleDoubleBlockingConst A using (CBlocked)
open import Tensor.BlockSort using (counts; bump)
open import Tensor.CertificateTransfer A using (Term)
open import Arithmetic.FinProductPower using (∏; Σ′; product-bound-const)
open import Data.Nat.Base using (ℕ; zero; suc; _+_; _*_; _^_; _≤_)
open import Data.Nat.Properties
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.List.Base using (List; []; _∷_; map; length)
open import Function.Base using (_∘_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong)

prodFin≡∏ : ∀ {m} (g : Fin m → ℕ) → prodFin g ≡ ∏ g
prodFin≡∏ {zero}  g = refl
prodFin≡∏ {suc m} g = cong (g zero *_) (prodFin≡∏ (g ∘ suc))

Σ-mono : ∀ {m} {f g : Fin m → ℕ} → (∀ i → f i ≤ g i) → Σ′ f ≤ Σ′ g
Σ-mono {zero}  h = ≤-refl
Σ-mono {suc m} h = +-mono-≤ (h zero) (Σ-mono (h ∘ suc))

Σ-bump : ∀ {m} (x : Fin m) (c : Fin m → ℕ) → Σ′ (bump x c) ≡ suc (Σ′ c)
Σ-bump zero    c = refl
Σ-bump (suc x) c = trans (cong (c zero +_) (Σ-bump x (c ∘ suc))) (+-suc (c zero) (Σ′ (c ∘ suc)))

Σ-zero : ∀ {m} → Σ′ {m} (λ _ → 0) ≡ 0
Σ-zero {zero}  = refl
Σ-zero {suc m} = Σ-zero {m}

-- Every letter of the word is counted once.
sum-counts : ∀ {m} (w : List (Fin m)) → Σ′ (counts w) ≡ length w
sum-counts {m} []  = Σ-zero {m}
sum-counts {m} (x ∷ w) = trans (Σ-bump x (counts w)) (cong suc (sum-counts w))

module _ (Rg : Regrouping∼) {m : ℕ} (S : Fin m → Pow 1)
         (L X q r : Fin m → ℕ) where

  -- κ: the overhead constant, independent of n.
  κ : ℕ
  κ = ∏ (λ i → suc bound ^ L i)

  budget-from-rate : ∀ (w : List (Fin m)) (y n : ℕ) → 1 ≤ y → (∀ i → X i ≤ y ^ L i) →
    (∀ i → counts w i ≡ q i * L i + r i) → length w ≤ n →
    prodFin (letter-bound Rg S L X q r) ≤ κ * y ^ n
  budget-from-rate w y n 1≤y hy hc hn =
    ≤-trans (≤-reflexive (prodFin≡∏ (letter-bound Rg S L X q r)))
      (product-bound-const X L q (λ i → suc bound ^ L i) y n 1≤y hy
        (≤-trans (Σ-mono {f = λ i → L i * q i} {g = counts w} (λ i → lq≤ i))
                 (≤-trans (≤-reflexive (sum-counts w)) hn)))
    where
    lq≤ : ∀ i → L i * q i ≤ counts w i
    lq≤ i = ≤-trans (≤-reflexive (*-comm (L i) (q i)))
              (≤-trans (m≤m+n (q i * L i) (r i)) (≤-reflexive (sym (hc i))))

  mkCBlocked : ∀ {k} (t : Term k) (w : List (Fin m)) (y n : ℕ) →
    F (Term.factor t) ≤ F (prod Rg (map S w)) →
    (∀ i → Pw Rg (S i) (L i) ≤ X i) → (∀ i → r i ≤ L i) →
    (∀ i → counts w i ≡ q i * L i + r i) →
    1 ≤ y → (∀ i → X i ≤ y ^ L i) → length w ≤ n →
    CBlocked Rg S L X q r t κ y n
  mkCBlocked t w y n f≤ hX hr hc 1≤y hy hn = record
    { word = w ; factor≤ = f≤ ; hX = hX ; hr = hr ; hc = hc
    ; budget = budget-from-rate w y n 1≤y hy hc hn }

