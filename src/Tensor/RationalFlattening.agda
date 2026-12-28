{-# OPTIONS --safe --without-K #-}
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (∃; _,_)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
module Tensor.RationalFlattening {q : ℕ}
  {_⊕_ _⊗_ : Fin q → Fin q → Fin q} {⊖_ : Fin q → Fin q} {𝟘 𝟙 : Fin q}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → _⊗_ x y ≡ 𝟙)
  (nontrivial : 𝟙 ≢ 𝟘) (a b : ℕ) where

open import Data.Nat.Base using (_≤_; _^_; _*_; NonZero; suc)
open import Data.Nat.Properties using (≤-trans; *-monoʳ-≤)
open import Data.List.Base using (List; map; length)
open import Relation.Binary.PropositionalEquality using (subst)
open import Tensor.AdmissibleFlattening isField inverse nontrivial a b using (flattening)
open import Tensor.AdmissibleFlatteningPerm isField inverse nontrivial a b using (flatteningRegrouping)
open import Tensor.AdmissibleFlatteningDecomp isField inverse nontrivial a b using (word-presentation)
open import Tensor.AdmissibleFunctional using (AdmissibleFunctional)
open AdmissibleFunctional flattening using (Pow; F; bound)
open import Tensor.AdmissibleRegrouping2 flattening using (prod)
open import Tensor.AdmissibleRateBound2 flattening using (Pw)
open import Tensor.AdmissibleDoubleBlockingDecomp flattening using (factor≤-≋; length≤-≋)
open import Tensor.CertificateTransfer flattening using (Term)
open import Tensor.RationalBlocking flattening using (word)
open import Arithmetic.FinProductPower using (∏)

private Rg = flatteningRegrouping

term-bound : ∀ {m k} (S : Fin m → Pow 1) (L X : Fin m → ℕ) (nz : ∀ i → NonZero (L i))
  (t : Term k) (w : List (Fin m)) (e : k ≡ length (map S w)) u v n →
  subst Pow e (Term.factor t) ≡ prod Rg (map S w) →
  (∀ i → Pw Rg (S i) (L i) ≤ X i) → v ≤ u → (∀ i → v ^ L i * X i ≤ u ^ L i) → k ≤ n →
  v ^ n * F {k} (Term.factor t) ≤ ∏ (λ i → suc bound ^ L i) * u ^ n
term-bound S L X nz t w e u v n eq hx vu rate kn =
  ≤-trans (*-monoʳ-≤ (v ^ n) (factor≤-≋ Rg S t w presentation))
    (word Rg S L X nz u v vu hx rate n w (length≤-≋ Rg S t w presentation kn))
  where
  presentation = word-presentation S w t e eq
