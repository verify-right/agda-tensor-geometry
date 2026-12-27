{-# OPTIONS --safe --without-K #-}
-- Typed word terms: the presentation hypothesis of `AdmissibleDoubleBlockingDecomp` by construction.
--
-- `Term k` carries an arbitrary factor in the abstract `Pow k`, so "the factor is a tensor word"
-- must be assumed.  A `WTerm S` stores the word w : List (Fin m) itself and its factor is
-- *defined* as `prod Rg (map S w)`, of degree `length (map S w)`.  For such a term
--   * the presentation  factor ≋ prod (map S w)  holds by reflexivity (`presentation`);
--   * the factor bound is an equality (`factor≤`);
--   * the degree bound  k ≤ n  becomes  length w ≤ n  (`degree`), and is an equality
--     when the word is drawn from Fin m ^ n.
-- Still hypotheses of `mkCBlocked-w`: L i ≠ 0, the rate comparison X i ≤ y ^ L i with 1 ≤ y,
-- and the block bounds Pw (S i) (L i) ≤ X i.  The expansion of B_n = (⊞ Sᵢ)^⊗n into word terms
-- needs ⊗ to distribute over ⊞ in its second argument, which `AdmissibleFunctional` does not
-- provide (only the first); see reports/AR-9-direct-blocker.md.
open import Tensor.AdmissibleFunctional using (AdmissibleFunctional)
module Tensor.AdmissibleWordTerms (A : AdmissibleFunctional) where

open AdmissibleFunctional A
open import Tensor.AdmissibleRegrouping2 A using (Regrouping∼; prod; _≋_)
open import Tensor.AdmissibleRateBound2 A using (Pw)
open import Tensor.AdmissibleDoubleBlockingConst A using (CBlocked)
open import Tensor.AdmissibleDoubleBlockingProduct A using (κ)
open import Tensor.AdmissibleDoubleBlockingDecomp A using (mkCBlocked-≋; quot; rem)
open import Tensor.BlockSort using (counts)
open import Tensor.CertificateTransfer A using (Term; term′)
open import Data.Nat.Base using (ℕ; _≤_; _^_; NonZero)
import Data.Nat.Properties
open import Data.Product.Base using (_,_)
open import Data.Fin.Base using (Fin)
open import Data.List.Base using (List; map; length)
open import Data.List.Properties using (length-map)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans)
open import Relation.Binary.Structures using (IsEquivalence)

module _ (Rg : Regrouping∼) {m : ℕ} (S : Fin m → Pow 1) where
  private module R = Regrouping∼ Rg

  -- A nonzero scalar times a word of letters.
  record WTerm : Set where
    constructor wterm
    field
      coeff   : Scalar
      nonzero : Nonzero coeff
      word    : List (Fin m)

  -- Its underlying term: the factor is the word product, in degree length (map S w).
  toTerm : (t : WTerm) → Term (length (map S (WTerm.word t)))
  toTerm (wterm α nz w) = term′ α nz (prod Rg (map S w))

  presentation : (t : WTerm) → _≋_ Rg (Term.factor (toTerm t)) (prod Rg (map S (WTerm.word t)))
  presentation (wterm α nz w) = refl , IsEquivalence.refl R.∼-equiv

  factor≤ : (t : WTerm) → F (Term.factor (toTerm t)) ≤ F (prod Rg (map S (WTerm.word t)))
  factor≤ t = Data.Nat.Properties.≤-refl

  -- `mkCBlocked` for a word term: only the rate data remain hypotheses; the degree hypothesis
  -- is `length w ≤ n`.
  mkCBlocked-w : ∀ (L X : Fin m → ℕ) (nz : ∀ i → NonZero (L i)) (t : WTerm) (y n : ℕ) →
    (∀ i → Pw Rg (S i) (L i) ≤ X i) → 1 ≤ y → (∀ i → X i ≤ y ^ L i) →
    length (WTerm.word t) ≤ n →
    CBlocked Rg S L X (quot L nz (counts (WTerm.word t))) (rem L nz (counts (WTerm.word t)))
      (toTerm t) (κ Rg S L X (quot L nz (counts (WTerm.word t))) (rem L nz (counts (WTerm.word t)))) y n
  mkCBlocked-w L X nz t y n hX 1≤y hy ℓ≤n =
    mkCBlocked-≋ Rg S L X nz (toTerm t) (WTerm.word t) y n (presentation t) hX 1≤y hy
      (Data.Nat.Properties.≤-trans (Data.Nat.Properties.≤-reflexive (length-map S (WTerm.word t))) ℓ≤n)
