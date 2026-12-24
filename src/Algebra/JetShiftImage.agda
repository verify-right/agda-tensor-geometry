{-# OPTIONS --safe --without-K #-}
-- Closed form of the image basis of a pivot block.
--
-- The block T_L(t^σ) is a partial permutation matrix with ones at (c + σ, c), c < L ∸ σ (`Tp-shift-pp`).
-- By `Algebra.KImageBasisPP.pp-image-col` its image basis consists of the standard columns e_{c+σ}:
-- `shift-image-col` states this, and `toℕ-shift-ι` gives the index c + σ.
-- Reference: S. Lang, Linear Algebra, 3rd ed., Springer, 1987, Ch. V §3.
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
open import Relation.Binary.Definitions using (DecidableEquality)
module Algebra.JetShiftImage {A : Set}
  {_⊕_ _⊗_ : A → A → A} {⊖_ : A → A} {𝟘 𝟙 : A}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (_≟_ : DecidableEquality A)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (1≢0 : 𝟙 ≢ 𝟘)
  where

import Algebra.Polynomial.Base isField as PB
open PB using (Ring)
open import Algebra.JetShift isField _≟_ inverse 1≢0 using (Tp-shift-pp)
import Algebra.KImageBasis Ring (λ a → a ≟ 𝟘) inverse 1≢0 as KI
import Algebra.KImageBasisPP Ring (λ a → a ≟ 𝟘) inverse 1≢0 as KP
import Algebra.KCoordinateDimension Ring (λ a → a ≟ 𝟘) inverse 1≢0 as KA
import Matrix.Equivalence Ring as EK
open import Matrix.PartialPermutation Ring using (PP)
open import Data.Nat.Base using (ℕ; _∸_; _+_)
open import Data.Fin.Base using (Fin; toℕ)
import Data.Fin.Properties as FP
open import Relation.Binary.PropositionalEquality as P using (refl)

module _ (L σ : ℕ) where
  private pp = Tp-shift-pp L σ

  -- the c-th basis vector of the pivot block is the standard column e_{c+σ}
  shift-image-col : ∀ (c : Fin (L ∸ σ)) →
    KI.image-col EK.refl-equivalent pp c KA.≋ KA.δ (PP.ι pp c)
  shift-image-col = KP.pp-image-col pp

  toℕ-shift-ι : ∀ (c : Fin (L ∸ σ)) → toℕ (PP.ι pp c) ≡ toℕ c + σ
  toℕ-shift-ι c = FP.toℕ-fromℕ< _
