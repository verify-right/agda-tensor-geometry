{-# OPTIONS --safe --without-K #-}
-- Bounding F on the word expansion B^⊗n ≈ Σ_w S_w of `Tensor.AdmissibleRightBilinear`.
--
-- Three bridges between `wordProd` (`Vec`, equality up to ≈) and `prod` (`List`, up to ∼):
--   * `wordProd-≋`   wordProd w ≋ prod Rg (map S (toList w)), with the degree transport
--                    n ≡ length (map S (toList w)) as the first component of ≋;
--   * `F-wordProd`   F (wordProd w) ≡ F (prod Rg (map S (toList w)));
--   * `word-F-bound` F (prod Rg (map S w)) ≤ κ · yⁿ for every word of length ≤ n, from
--                    `word-rate-bound` and `budget-from-rate`.  No `Term` is built, so no
--                    nonzero coefficient is needed.
-- The nested sum: F (sumFin k f) ≤ (k+1)·c and F (Σw n f) ≤ (k+1)ⁿ·c when every summand is ≤ c
-- (`F-sumFin`, `F-Σw`), hence
--   `pow-bound`   F (pow n) ≤ (k+1)ⁿ · (κ · yⁿ).
-- The factor (k+1)ⁿ is the number of words.  F is only subadditive, so each word is charged
-- (cf. the trap in `Tensor.CertificateTransfer`); the bound has rate (k+1)·y, not y.
-- The alphabet `Fin (suc k)` is nonempty by type, since the interface has no zero tensor.
open import Tensor.AdmissibleFunctional using (AdmissibleFunctional)
module Tensor.AdmissibleWordExpansionBound (A : AdmissibleFunctional) where

open AdmissibleFunctional A
open import Tensor.AdmissibleRegrouping2 A using (Regrouping∼; prod; _≋_; ≋-congʳ; F-≋; ∼→≋)
open import Tensor.AdmissibleRightBilinear A
  using (RightBilinear; sumFin; Σw; pow; wordProd; pow-expand; sumFin-cong)
open import Tensor.AdmissibleDoubleBlocking A using (word-rate-bound)
open import Tensor.AdmissibleDoubleBlockingProduct A using (budget-from-rate; κ)
open import Tensor.AdmissibleDoubleBlockingDecomp A using (quot; rem; quot-rem; rem≤)
open import Tensor.AdmissibleRateBound2 A using (Pw)
open import Tensor.BlockSort using (counts)
open import Data.Nat.Base using (ℕ; zero; suc; _+_; _*_; _^_; _≤_; NonZero)
open import Data.Nat.Properties using (≤-trans; ≤-reflexive; ≤-refl; +-mono-≤; *-assoc; +-identityʳ; *-identityˡ)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Product.Base using (_,_)
open import Data.Vec.Base using (Vec; []; _∷_; toList)
open import Data.Vec.Properties using (length-toList)
open import Data.List.Base using (List; map; length)
open import Data.List.Properties using (length-map)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans)
open import Relation.Binary.Structures using (IsEquivalence)

private module E {n} = IsEquivalence (≈-equiv {n})

------------------------------------------------------------------------
-- Words as lists

module _ (R : RightBilinear) (Rg : Regrouping∼) {k : ℕ} (S : Fin (suc k) → Pow 1) where

  wordProd-≋ : ∀ {n} (w : Vec (Fin (suc k)) n) → _≋_ Rg (wordProd R S w) (prod Rg (map S (toList w)))
  wordProd-≋ []       = refl , IsEquivalence.refl (Regrouping∼.∼-equiv Rg)
  wordProd-≋ (i ∷ w)  = ≋-congʳ Rg (S i) (wordProd-≋ w)

  F-wordProd : ∀ {n} (w : Vec (Fin (suc k)) n) → F (wordProd R S w) ≡ F (prod Rg (map S (toList w)))
  F-wordProd w = F-≋ Rg (wordProd-≋ w)

  -- Degree transport: the list has length n.
  degree : ∀ {n} (w : Vec (Fin (suc k)) n) → length (map S (toList w)) ≡ n
  degree w = trans (length-map S (toList w)) (length-toList w)

------------------------------------------------------------------------
-- F on nested sums

module _ (R : RightBilinear) where

  -- Linear in the number of summands.
  F-sumFin : ∀ {d} k (f : Fin (suc k) → Pow d) (c : ℕ) → (∀ i → F (f i) ≤ c) → F (sumFin R k f) ≤ suc k * c
  F-sumFin zero f c h = ≤-trans (h zero) (≤-reflexive (sym (+-identityʳ c)))
  F-sumFin (suc k) f c h = ≤-trans (add (f zero) (sumFin R k (λ i → f (suc i))))
    (+-mono-≤ (h zero) (F-sumFin k (λ i → f (suc i)) c (λ i → h (suc i))))

  -- One factor suc k per letter: (k+1)ⁿ words.
  F-Σw : ∀ {k d} n (f : Vec (Fin (suc k)) n → Pow d) (c : ℕ) →
    (∀ w → F (f w) ≤ c) → F (Σw R n f) ≤ suc k ^ n * c
  F-Σw zero f c h = ≤-trans (h []) (≤-reflexive (sym (+-identityʳ c)))
  F-Σw {k} (suc n) f c h =
    ≤-trans (F-sumFin k (λ i → Σw R n (λ w → f (i ∷ w))) (suc k ^ n * c)
               (λ i → F-Σw n (λ w → f (i ∷ w)) c (λ w → h (i ∷ w))))
            (≤-reflexive (sym (*-assoc (suc k) (suc k ^ n) c)))

  module _ (Rg : Regrouping∼) {k : ℕ} (S : Fin (suc k) → Pow 1) where

    -- Every word product bounded by c bounds the power.
    pow-bound-by : ∀ n (c : ℕ) → (∀ (w : Vec (Fin (suc k)) n) → F (prod Rg (map S (toList w))) ≤ c) →
      F (pow R S n) ≤ suc k ^ n * c
    pow-bound-by n c h =
      ≤-trans (≤-reflexive (F-cong (pow-expand R S n)))
        (F-Σw n (wordProd R S) c (λ w → ≤-trans (≤-reflexive (F-wordProd R Rg S w)) (h w)))

    -- Per-word bound from a block length L ≠ 0 and the rate comparison X i ≤ y^(L i).
    word-F-bound : ∀ (L X : Fin (suc k) → ℕ) (nz : ∀ i → NonZero (L i)) (y n : ℕ) →
      (∀ i → Pw Rg (S i) (L i) ≤ X i) → 1 ≤ y → (∀ i → X i ≤ y ^ L i) →
      ∀ (w : List (Fin (suc k))) → length w ≤ n →
      F (prod Rg (map S w)) ≤ κ Rg S L X (quot L nz (counts w)) (rem L nz (counts w)) * y ^ n
    word-F-bound L X nz y n hX 1≤y hy w ℓ≤n =
      ≤-trans (word-rate-bound Rg S L X (quot L nz (counts w)) (rem L nz (counts w)) w hX
                 (rem≤ L nz (counts w)) (quot-rem L nz (counts w)))
              (budget-from-rate Rg S L X (quot L nz (counts w)) (rem L nz (counts w)) w y n 1≤y hy
                 (quot-rem L nz (counts w)) ℓ≤n)

    -- (k+1)ⁿ · κ · yⁿ for the power, κ the overhead constant (independent of the word and n).
    pow-bound : ∀ (L X : Fin (suc k) → ℕ) (nz : ∀ i → NonZero (L i)) (y n : ℕ) →
      (∀ i → Pw Rg (S i) (L i) ≤ X i) → 1 ≤ y → (∀ i → X i ≤ y ^ L i) →
      F (pow R S n) ≤ suc k ^ n * (κ Rg S L X (λ _ → 0) (λ _ → 0) * y ^ n)
    pow-bound L X nz y n hX 1≤y hy =
      pow-bound-by n _ (λ w → ≤-trans
        (word-F-bound L X nz y n hX 1≤y hy (toList w) (≤-reflexive (length-toList w)))
        ≤-refl)
