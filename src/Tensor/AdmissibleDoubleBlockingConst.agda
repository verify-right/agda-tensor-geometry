{-# OPTIONS --safe --without-K #-}
-- Double blocking with a constant: the per-term bound of `Tensor.RateTransferConst`
-- from `Tensor.AdmissibleDoubleBlocking.word-rate-bound`.
--
-- `Tensor.AdmissibleDoubleBlocking.Blocked` assumed ∏ᵢ letter-bound ≤ yⁿ, which fails
-- in general because letter-bound contains the overhead (1+bound)^{L_i}.  `CBlocked`
-- assumes ∏ᵢ letter-bound ≤ κ·yⁿ instead, for a constant κ.  The bound field is then
-- `ConstCertificates.first-bound`, and `Tensor.RateTransferConst.rate-comparison` removes
-- κ.  `budget` remains a hypothesis.  Since letter-bound i = X_i^{qᵢ}·(1+bound)^{L_i},
-- it holds with κ = ∏ᵢ(1+bound)^{L_i} (independent of n) whenever ∏ᵢ X_i^{qᵢ} ≤ yⁿ;
-- that inequality is the rate comparison between the X_i and y and is not derived here.
open import Tensor.AdmissibleFunctional using (AdmissibleFunctional)
module Tensor.AdmissibleDoubleBlockingConst (A : AdmissibleFunctional) where

open AdmissibleFunctional A
open import Tensor.AdmissibleRegrouping2 A using (Regrouping∼; prod)
open import Tensor.AdmissibleRateBound2 A using (Pw)
open import Tensor.AdmissibleDoubleBlocking A using (prodFin; letter-bound; word-rate-bound)
open import Tensor.BlockSort using (counts)
open import Tensor.CertificateTransfer A using (Term)
open import Data.Nat.Base using (ℕ; _+_; _*_; _^_; _≤_)
open import Data.Nat.Properties using (≤-trans)
open import Data.Fin.Base using (Fin)
open import Data.List.Base using (List; map)
open import Data.List.Relation.Unary.All using (All) renaming (map to map′)
open import Relation.Binary.PropositionalEquality using (_≡_)

module _ (Rg : Regrouping∼) {m : ℕ} (S : Fin m → Pow 1)
         (L X q r : Fin m → ℕ) where

  record CBlocked {k} (t : Term k) (κ y n : ℕ) : Set where
    field
      word   : List (Fin m)
      factor≤ : F (Term.factor t) ≤ F (prod Rg (map S word))
      hX     : ∀ i → Pw Rg (S i) (L i) ≤ X i
      hr     : ∀ i → r i ≤ L i
      hc     : ∀ i → counts word i ≡ q i * L i + r i
      budget : prodFin (letter-bound Rg S L X q r) ≤ κ * y ^ n

  first-bound : ∀ {k} {t : Term k} {κ y n} → CBlocked t κ y n → F (Term.factor t) ≤ κ * y ^ n
  first-bound b = ≤-trans factor≤ (≤-trans (word-rate-bound Rg S L X q r word hX hr hc) budget)
    where open CBlocked b

  rest-bound : ∀ {k κ y n} {ts : List (Term k)} →
    All (λ t → CBlocked t κ y n) ts → All (λ u → F (Term.factor u) ≤ κ * y ^ n) ts
  rest-bound = map′ first-bound
