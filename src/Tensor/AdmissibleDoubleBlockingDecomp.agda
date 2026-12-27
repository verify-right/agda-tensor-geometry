{-# OPTIONS --safe --without-K #-}
-- What `Tensor.AdmissibleDoubleBlockingProduct.mkCBlocked` can take from a word presentation.
--
-- A `Term k` is only a nonzero coefficient and an arbitrary factor in `Pow k`; the
-- library says nothing about how the factor is built.  Hence no word exists for an
-- arbitrary term, and the three hypotheses of `mkCBlocked` cannot be derived from
-- `Term` alone (a model in which `Pow k` has an element that is not a ∼-product of
-- letters falsifies them).  They are derived here from one hypothesis,
--   a presentation  Term.factor t ≋ prod Rg (map S w),
-- where ≋ is the degree-crossing relation of `Tensor.AdmissibleRegrouping2`:
--   (2) `factor≤`     F (Term.factor t) ≡ F (prod …), so ≤, by `F-≋`;
--   (3) length w ≡ k  is the degree component of ≋, so length w ≤ n  iff  k ≤ n;
--   (1b) counts w i = q i · L i + r i with r i < L i, by division with remainder,
--        whenever every block length L i is positive.
open import Tensor.AdmissibleFunctional using (AdmissibleFunctional)
module Tensor.AdmissibleDoubleBlockingDecomp (A : AdmissibleFunctional) where

open AdmissibleFunctional A
open import Tensor.AdmissibleRegrouping2 A using (Regrouping∼; prod; _≋_; F-≋)
open import Tensor.AdmissibleRateBound2 A using (Pw)
open import Tensor.AdmissibleDoubleBlockingConst A using (CBlocked)
open import Tensor.AdmissibleDoubleBlockingProduct A using (mkCBlocked; κ)
open import Tensor.BlockSort using (counts)
open import Tensor.CertificateTransfer A using (Term)
open import Data.Nat.Base using (ℕ; _+_; _*_; _^_; _≤_; NonZero; _<_)
open import Data.Nat.Properties using (≤-trans; ≤-reflexive; <⇒≤; +-comm)
open import Data.Nat.DivMod using (_/_; _%_; m≡m%n+[m/n]*n; m%n<n)
open import Data.Fin.Base using (Fin)
open import Data.List.Base using (List; map; length)
open import Data.List.Properties using (length-map)
open import Data.Product.Base using (Σ; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; subst)

-- Division with remainder for letter counts.
module _ {m : ℕ} (L : Fin m → ℕ) (nz : ∀ i → NonZero (L i)) (c : Fin m → ℕ) where
  quot rem : Fin m → ℕ
  quot i = c i / L i
    where instance _ = nz i
  rem i = c i % L i
    where instance _ = nz i

  quot-rem : ∀ i → c i ≡ quot i * L i + rem i
  quot-rem i = trans (m≡m%n+[m/n]*n (c i) (L i)) (+-comm (c i % L i) ((c i / L i) * L i))
    where instance _ = nz i

  rem≤ : ∀ i → rem i ≤ L i
  rem≤ i = <⇒≤ (m%n<n (c i) (L i)) where instance _ = nz i

-- (2) and (3) from a presentation of the factor as a word product.
module _ (Rg : Regrouping∼) {m : ℕ} (S : Fin m → Pow 1) where

  factor≤-≋ : ∀ {k} (t : Term k) (w : List (Fin m)) →
    _≋_ Rg (Term.factor t) (prod Rg (map S w)) → F (Term.factor t) ≤ F (prod Rg (map S w))
  factor≤-≋ t w e = ≤-reflexive (F-≋ Rg e)

  length≤-≋ : ∀ {k n} (t : Term k) (w : List (Fin m)) →
    _≋_ Rg (Term.factor t) (prod Rg (map S w)) → k ≤ n → length w ≤ n
  length≤-≋ t w (e , _) k≤n = ≤-trans (≤-reflexive (trans (sym (length-map S w)) (sym e))) k≤n

  -- `mkCBlocked` from a presentation, with q, r the quotient and remainder of the counts.
  mkCBlocked-≋ : ∀ (L X : Fin m → ℕ) (nz : ∀ i → NonZero (L i)) {k} (t : Term k)
    (w : List (Fin m)) (y n : ℕ) →
    _≋_ Rg (Term.factor t) (prod Rg (map S w)) →
    (∀ i → Pw Rg (S i) (L i) ≤ X i) → 1 ≤ y → (∀ i → X i ≤ y ^ L i) → k ≤ n →
    CBlocked Rg S L X (quot L nz (counts w)) (rem L nz (counts w)) t
      (κ Rg S L X (quot L nz (counts w)) (rem L nz (counts w))) y n
  mkCBlocked-≋ L X nz t w y n e hX 1≤y hy k≤n =
    mkCBlocked Rg S L X (quot L nz (counts w)) (rem L nz (counts w)) t w y n
      (factor≤-≋ t w e) hX (rem≤ L nz (counts w)) (quot-rem L nz (counts w))
      1≤y hy (length≤-≋ t w e k≤n)
