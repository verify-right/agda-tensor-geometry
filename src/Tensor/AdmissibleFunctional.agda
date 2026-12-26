{-# OPTIONS --safe --without-K #-}
-- Admissible functionals on tensor powers (the interface of Strassen's asymptotic spectrum).
--
-- Setting.  A *graded tensor algebra* has, for each n, a set `Pow n` of tensors in the
-- n-th tensor power of a fixed space, with
--     sum       ⊞ : Pow n → Pow n → Pow n,
--     product   ⊗ : Pow n → Pow m → Pow (n + m),
--     scaling   • : Scalar → Pow n → Pow n,       `unit : Pow 0`,
-- and an equivalence ≈ on each `Pow n` (the tensors are equal as multilinear data) that
-- makes ⊗ additive and homogeneous in its first argument.
--
-- An *admissible functional* is a family F : Pow n → ℕ (multiplicative convention: values
-- like ranks, not their logarithms) with
--   (i)   `add`    F (S ⊞ T) ≤ F S + F T
--   (ii)  `mul`    F (S ⊗ U) ≤ F S * F U
--   (iii) `perm`   F (U ⊗ T) = F (T ⊗ U)   (after transporting along n + m = m + n)
--   (iv)  `scale`  F (α • T) = F T          for α ≠ 0
--   (v)   `bdd`    F T ≤ B for all T : Pow 1
-- plus the normalisation F unit ≤ 1 and invariance under ≈.  These are the axioms of
-- the admissibility definition (Definition 2.1 as cited in the review report, not re-read) of Christandl–Hoeberechts–Nieuwboer–Vrana–Zuiddam, arXiv:2411.15789v2 ("Asymptotic tensor rank is
-- characterized by polynomials"), which abstract Strassen's spectral points
-- [Strassen, J. reine angew. Math. 384 (1988), https://doi.org/10.1515/crll.1988.384.102].
-- Here values are in ℕ; ℚ≥0-valued functionals (such as p-adic absolute values) need an
-- ordered semiring in place of ℕ and are not covered.
--
-- Rates.  `Rate≤ F T r` states ∀ ε > 0 ∃ n, F_n(T^⊗n) ≤ (r + ε)^n without reals; this
-- module only proves the finite statements.  Instances: flattening rank
-- (`Tensor.AdmissibleFlattening`).  Non-instances (height, with explicit witnesses):
-- `Tensor.AdmissibleHeightExample`.  The transfer theorem of `Tensor.CertificateTransfer`
-- uses (i), (ii), (iv) only; (iii) and (v) are part of the definition but not needed there.
module Tensor.AdmissibleFunctional where

open import Data.Nat.Base using (ℕ; _+_; _*_; _≤_)
open import Data.Nat.Properties using (+-comm)

open import Relation.Binary.Core using (Rel)
open import Relation.Binary.Structures using (IsEquivalence)
open import Relation.Binary.PropositionalEquality using (_≡_; subst)

record AdmissibleFunctional : Set₁ where
  infix 4 _≈_
  infixl 6 _⊞_
  infixl 7 _⊗_
  infixr 8 _•_
  field
    Scalar  : Set
    Nonzero : Scalar → Set
    Pow     : ℕ → Set
    _≈_     : ∀ {n} → Pow n → Pow n → Set
    ≈-equiv : ∀ {n} → IsEquivalence (_≈_ {n})
    _⊞_     : ∀ {n} → Pow n → Pow n → Pow n
    _⊗_     : ∀ {n m} → Pow n → Pow m → Pow (n + m)
    _•_     : ∀ {n} → Scalar → Pow n → Pow n
    unit    : Pow 0
    -- ⊗ is additive and homogeneous in its first argument, and respects ≈.
    ⊗-congˡ  : ∀ {n m} {S S′ : Pow n} {U : Pow m} → S ≈ S′ → S ⊗ U ≈ S′ ⊗ U
    ⊗-distrib : ∀ {n m} (S T : Pow n) (U : Pow m) → (S ⊞ T) ⊗ U ≈ (S ⊗ U) ⊞ (T ⊗ U)
    ⊗-scale   : ∀ {n m} α (S : Pow n) (U : Pow m) → (α • S) ⊗ U ≈ α • (S ⊗ U)
    ⊞-cong    : ∀ {n} {S S′ T T′ : Pow n} → S ≈ S′ → T ≈ T′ → S ⊞ T ≈ S′ ⊞ T′
    -- the functional
    F       : ∀ {n} → Pow n → ℕ
    F-cong  : ∀ {n} {S T : Pow n} → S ≈ T → F S ≡ F T
    add     : ∀ {n} (S T : Pow n) → F (S ⊞ T) ≤ F S + F T
    mul     : ∀ {n m} (S : Pow n) (U : Pow m) → F (S ⊗ U) ≤ F S * F U
    perm    : ∀ {n m} (T : Pow n) (U : Pow m) →
              F (U ⊗ T) ≡ F (subst Pow (+-comm n m) (T ⊗ U))
    scale   : ∀ {n} α (T : Pow n) → Nonzero α → F (α • T) ≡ F T
    bound   : ℕ
    bdd     : ∀ (T : Pow 1) → F T ≤ bound
    unit-F  : F unit ≤ 1
