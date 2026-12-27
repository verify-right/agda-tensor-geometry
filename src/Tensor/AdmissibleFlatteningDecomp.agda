{-# OPTIONS --safe --without-K #-}
-- `mkCBlocked-≋` for flattening rank.
--
-- `Tensor.AdmissibleFlatteningPerm.flatteningRegrouping` shows that flattening rank
-- satisfies the regrouping laws up to row and column permutations.  Hence the
-- decomposition of `Tensor.AdmissibleDoubleBlockingDecomp` applies: a term whose factor is
-- permutation-equivalent to a tensor word w yields the three block-length facts
-- (factor bound, length bound, count division with remainder) used by `CBlocked`.
--
-- What remains as hypotheses (they are statements about the data, not about flattening):
--   * the presentation  Term.factor t ≋ prod (map S w);
--   * the rate comparison  X i ≤ y ^ L i  and  1 ≤ y;
--   * the degree bound  k ≤ n.
-- A factor equal to a word product is presented by reflexivity (`word-presentation`).
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (∃; _,_)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
module Tensor.AdmissibleFlatteningDecomp {q : ℕ}
  {_⊕_ _⊗_ : Fin q → Fin q → Fin q} {⊖_ : Fin q → Fin q} {𝟘 𝟙 : Fin q}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → _⊗_ x y ≡ 𝟙)
  (nontrivial : 𝟙 ≢ 𝟘) (a b : ℕ) where

open import Data.Nat.Base using (_≤_; _^_; NonZero)
open import Data.List.Base using (List; map; length)
open import Relation.Binary.Structures using (IsEquivalence)
open import Relation.Binary.PropositionalEquality using (subst; sym)
open import Tensor.AdmissibleFlattening isField inverse nontrivial a b using (flattening)
open import Tensor.AdmissibleFlatteningPerm isField inverse nontrivial a b using (flatteningRegrouping)
open import Tensor.AdmissibleFunctional using (AdmissibleFunctional)
open AdmissibleFunctional flattening using (Pow)
open import Tensor.AdmissibleRegrouping2 flattening using (Regrouping∼; _≋_; prod)
open import Tensor.AdmissibleRateBound2 flattening using (Pw)
open import Tensor.AdmissibleDoubleBlockingDecomp flattening using (mkCBlocked-≋; quot; rem)
open import Tensor.AdmissibleDoubleBlockingConst flattening using (CBlocked)
open import Tensor.AdmissibleDoubleBlockingProduct flattening using (κ)
open import Tensor.BlockSort using (counts)
open import Tensor.CertificateTransfer flattening using (Term)

private Rg = flatteningRegrouping

flattening-mkCBlocked : ∀ {m} (S : Fin m → Pow 1) (L X : Fin m → ℕ) (nz : ∀ i → NonZero (L i))
  {k} (t : Term k) (w : List (Fin m)) (y n : ℕ) →
  _≋_ Rg (Term.factor t) (prod Rg (map S w)) →
  (∀ i → Pw Rg (S i) (L i) ≤ X i) → 1 ≤ y → (∀ i → X i ≤ y ^ L i) → k ≤ n →
  CBlocked Rg S L X (quot L nz (counts w)) (rem L nz (counts w)) t
    (κ Rg S L X (quot L nz (counts w)) (rem L nz (counts w))) y n
flattening-mkCBlocked S = mkCBlocked-≋ Rg S

-- A factor equal to the word product, up to the degree identification k ≡ length w, is
-- presented by reflexivity of ∼.
word-presentation : ∀ {m} (S : Fin m → Pow 1) (w : List (Fin m)) {k} (t : Term k)
  (e : k ≡ length (map S w)) → subst Pow e (Term.factor t) ≡ prod Rg (map S w) →
  _≋_ Rg (Term.factor t) (prod Rg (map S w))
word-presentation S w t e p =
  e , subst (λ z → _∼_ {length (map S w)} z (prod Rg (map S w))) (sym p)
        (E.refl {length (map S w)} {prod Rg (map S w)})
  where open Regrouping∼ Rg using (_∼_; ∼-equiv)
        module E {n} = IsEquivalence (∼-equiv {n})
