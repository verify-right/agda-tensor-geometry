{-# OPTIONS --safe --without-K #-}
-- Rate (Σᵢ yᵢ) for the word expansion: per-letter rates yᵢ instead of one y.
--
-- If F(S_i^{⊗L_i}) ≤ X_i ≤ y_i^{L_i} with y_i ≥ 1 and L_i ≠ 0, every word w has
--   F (∏ map S w) ≤ κ · ∏_{letters i of w} y_i          (`word-F-bound-weighted`),
-- with the overhead κ of `Tensor.AdmissibleDoubleBlockingProduct`, and no length bound.
-- By `Tensor.AdmissibleWeightedWordBound.F-Σw-weighted`
--   F (pow n) ≤ κ · (Σᵢ y_i)ⁿ                            (`pow-bound-weighted`).
-- With y_i ≡ y this is a bound with rate (k+1)·y, as in `Tensor.AdmissibleWordExpansionBound`.
-- Key identity: ∏ᵢ y_i^{counts w i} = ∏ of the y-values of the letters of w (`∏-counts`).
open import Tensor.AdmissibleFunctional using (AdmissibleFunctional)
module Tensor.AdmissibleWeightedPowBound (A : AdmissibleFunctional) where

open AdmissibleFunctional A
open import Tensor.AdmissibleRegrouping2 A using (Regrouping∼; prod)
open import Tensor.AdmissibleRightBilinear A using (RightBilinear; pow; pow-expand; wordProd)
open import Tensor.AdmissibleWordExpansionBound A using (F-wordProd)
open import Tensor.AdmissibleWeightedWordBound A using (sumW; wprod; F-Σw-weighted)
open import Tensor.AdmissibleDoubleBlocking A using (word-rate-bound; prodFin; letter-bound)
open import Tensor.AdmissibleDoubleBlockingProduct A using (κ; prodFin≡∏)
open import Tensor.AdmissibleDoubleBlockingDecomp A using (quot; rem; quot-rem; rem≤)
open import Tensor.AdmissibleRateBound2 A using (Pw)
open import Tensor.BlockSort using (counts; bump)
open import Arithmetic.FinProductPower using (∏; ∏-mono; ∏-*; pow-comparison)
open import Data.Nat.Base using (ℕ; zero; suc; _+_; _*_; _^_; _≤_; NonZero; >-nonZero)
open import Data.Nat.Properties
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Vec.Base using (Vec; []; _∷_; toList)
open import Data.List.Base using (List; []; _∷_; map)
open import Function.Base using (_∘_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong)

-- Product of the y-values of the letters of a list.
lprod : ∀ {m} → (Fin m → ℕ) → List (Fin m) → ℕ
lprod y []       = 1
lprod y (x ∷ w)  = y x * lprod y w

∏-bump : ∀ {m} (y : Fin m → ℕ) (x : Fin m) (c : Fin m → ℕ) →
  ∏ (λ i → y i ^ bump x c i) ≡ y x * ∏ (λ i → y i ^ c i)
∏-bump {suc m} y zero c = trans (cong (λ t → t * ∏ (λ i → y (suc i) ^ c (suc i))) (refl {x = y zero * y zero ^ c zero}))
  (*-assoc (y zero) (y zero ^ c zero) (∏ (λ i → y (suc i) ^ c (suc i))))
∏-bump {suc m} y (suc x) c =
  trans (cong (y zero ^ c zero *_) (∏-bump (y ∘ suc) x (c ∘ suc)))
        (trans (sym (*-assoc (y zero ^ c zero) (y (suc x)) (∏ (λ i → y (suc i) ^ c (suc i)))))
          (trans (cong (_* ∏ (λ i → y (suc i) ^ c (suc i))) (*-comm (y zero ^ c zero) (y (suc x))))
                 (*-assoc (y (suc x)) (y zero ^ c zero) (∏ (λ i → y (suc i) ^ c (suc i))))))

∏-counts : ∀ {m} (y : Fin m → ℕ) (w : List (Fin m)) → ∏ (λ i → y i ^ counts w i) ≡ lprod y w
∏-counts {zero}  y []      = refl
∏-counts {suc m} y []      = trans (cong (1 *_) (∏-counts (y ∘ suc) [])) (*-identityˡ 1)
∏-counts y (x ∷ w) = trans (∏-bump y x (counts w)) (cong (y x *_) (∏-counts y w))

lprod-toList : ∀ {m n} (y : Fin (suc m) → ℕ) (w : Vec (Fin (suc m)) n) → lprod y (toList w) ≡ wprod y w
lprod-toList y []      = refl
lprod-toList y (x ∷ w) = cong (y x *_) (lprod-toList y w)

module _ (R : RightBilinear) (Rg : Regrouping∼) {k : ℕ} (S : Fin (suc k) → Pow 1) where

  word-F-bound-weighted : ∀ (L X y : Fin (suc k) → ℕ) (nz : ∀ i → NonZero (L i)) →
    (∀ i → Pw Rg (S i) (L i) ≤ X i) → (∀ i → 1 ≤ y i) → (∀ i → X i ≤ y i ^ L i) →
    ∀ (w : List (Fin (suc k))) → F (prod Rg (map S w)) ≤ κ Rg S L X (λ _ → 0) (λ _ → 0) * lprod y w
  word-F-bound-weighted L X y nz hX 1≤y hy w =
    ≤-trans (word-rate-bound Rg S L X q r w hX
               (rem≤ L nz (counts w)) (quot-rem L nz (counts w)))
      (≤-trans (≤-reflexive (prodFin≡∏ (letter-bound Rg S L X q r)))
        (≤-trans (≤-reflexive (∏-* (λ i → X i ^ q i) (λ i → suc bound ^ L i)))
          (≤-trans (≤-reflexive (*-comm (∏ (λ i → X i ^ q i)) (∏ (λ i → suc bound ^ L i))))
            (≤-trans (*-monoʳ-≤ (κ Rg S L X (λ _ → 0) (λ _ → 0)) letters)
                     (≤-reflexive (cong (κ Rg S L X (λ _ → 0) (λ _ → 0) *_) (∏-counts y w)))))))
    where
    q = quot L nz (counts w)
    r = rem L nz (counts w)
    letter : ∀ i → X i ^ q i ≤ y i ^ counts w i
    letter i = ≤-trans (pow-comparison {X i} {y i} {L i} (q i) (hy i))
      (^-monoʳ-≤ (y i) {{>-nonZero (1≤y i)}}
        (≤-trans (≤-reflexive (*-comm (L i) (q i)))
          (≤-trans (m≤m+n (q i * L i) (r i)) (≤-reflexive (sym (quot-rem L nz (counts w) i))))))
    letters : ∏ (λ i → X i ^ q i) ≤ ∏ (λ i → y i ^ counts w i)
    letters = ∏-mono letter

  pow-bound-weighted : ∀ (L X y : Fin (suc k) → ℕ) (nz : ∀ i → NonZero (L i)) (n : ℕ) →
    (∀ i → Pw Rg (S i) (L i) ≤ X i) → (∀ i → 1 ≤ y i) → (∀ i → X i ≤ y i ^ L i) →
    F (pow R S n) ≤ κ Rg S L X (λ _ → 0) (λ _ → 0) * sumW k y ^ n
  pow-bound-weighted L X y nz n hX 1≤y hy =
    ≤-trans (≤-reflexive (F-cong (pow-expand R S n)))
      (F-Σw-weighted R n y (wordProd R S) (κ Rg S L X (λ _ → 0) (λ _ → 0))
        (λ w → ≤-trans (≤-reflexive (F-wordProd R Rg S w))
          (≤-trans (word-F-bound-weighted L X y nz hX 1≤y hy (toList w))
                   (≤-reflexive (cong (κ Rg S L X (λ _ → 0) (λ _ → 0) *_) (lprod-toList y w))))))
