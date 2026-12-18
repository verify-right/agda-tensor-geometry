{-# OPTIONS --safe --without-K #-}
-- Gradings from sizes. For sz : Fin n → ℕ put deg i = −sz i. A matrix M whose entry (i, j) vanishes unless
-- sz j = sz i + 1 is homogeneous of degree +1: `Algebra.Graded.Homog deg deg sucℤ (act M)`.
open import Algebra.Bundles using (CommutativeRing)
module Algebra.GradedBySize {c ℓ} (R : CommutativeRing c ℓ) where

open CommutativeRing R hiding (-_)
open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Integer.Base using (ℤ; +_; -_) renaming (suc to sucℤ)
open import Data.Fin.Base using (Fin)
import Data.Integer.Properties as ℤP
open import Data.Sum.Base using (inj₁; inj₂)
open import Relation.Nullary using (yes; no)
open import Relation.Binary.PropositionalEquality as ≡ using (_≡_; _≢_)
open import Algebra.Graded R using (Deg; Supp; Homog)
open import Algebra.SpecialContraction using (_⟨$⟩_)
open import Algebra.MatrixContraction R using (act)
open import Matrix.Base semiring using (Matrix; sum; sum-cong-≋; sum-zero)

deg : ∀ {n} → (Fin n → ℕ) → Deg n
deg sz i = - (+ sz i)

-- sucℤ (−(s+1)) = −s.
suc-neg : ∀ s → sucℤ (- (+ suc s)) ≡ - (+ s)
suc-neg zero = ≡.refl
suc-neg (suc s) = ≡.refl

-- −(+ s) = −(+ t) gives s = t.
neg-inj : ∀ {s t} → - (+ s) ≡ - (+ t) → s ≡ t
neg-inj {s} {t} e = ℤP.+-injective (ℤP.neg-injective e)

homog-by-size : ∀ {n} (sz : Fin n → ℕ) (M : Matrix n n) → (∀ i j → sz j ≢ suc (sz i) → M i j ≈ 0#) →
  Homog (deg sz) (deg sz) sucℤ (act M)
homog-by-size {n} sz M vanish k x supp i ne = trans (sum-cong-≋ {n} term) (sum-zero n)
  where
  term : ∀ j → M i j * x j ≈ 0#
  term j with deg sz j ℤP.≟ k
  ... | no ¬e = trans (*-cong refl (supp j ¬e)) (zeroʳ _)
  ... | yes e = trans (*-cong (vanish i j bad) refl) (zeroˡ _)
    where
    bad : sz j ≢ suc (sz i)
    bad eq = ne (≡.trans (≡.cong (λ s → - (+ s)) (≡.sym (≡.refl {x = sz i})))
      (≡.trans (≡.sym (suc-neg (sz i))) (≡.cong sucℤ (≡.trans (≡.cong (λ s → - (+ s)) (≡.sym eq)) e))))
