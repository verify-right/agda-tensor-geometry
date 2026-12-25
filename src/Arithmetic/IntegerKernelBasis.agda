{-# OPTIONS --safe --without-K #-}
-- BC-6 (prefix): integer right-kernel generators of an integer matrix, with soundness and spanning.
--
-- For A : m × n over ℤ, `rightKernel A` is a k × n integer matrix K whose rows v satisfy A v = 0, and every
-- integer row family X (p × n) with A xᵢ = 0 for all rows factors as X = L · K.
-- Proof: `Integer.WeakKernel.integerWeakKernel` (Smith form U A V = D) applied to Aᵀ; the two statements
-- differ from it only by transposition (X · Aᵀ = 0 ⇔ A · Xᵀ = 0, using commutativity of ℤ).
-- Not proved here: linear independence of the generators, and rational denominator clearing
-- (x ∈ ℚⁿ, A x = 0 ⇒ d x ∈ ℤⁿ for a common denominator d > 0).
module Arithmetic.IntegerKernelBasis where

open import Data.Nat.Base using (ℕ)
open import Data.Integer.Base as ℤ using (ℤ; +_)
import Data.Integer.Properties as ZP
open import Data.Product.Base using (Σ; ∃; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; trans)
open import Algebra.Bundles using (CommutativeRing)
open import Matrix.Base (CommutativeRing.semiring ZP.+-*-commutativeRing)
open import Freyd.Kernel ZP.+-*-commutativeRing using (WeakKernel)
open import Integer.WeakKernel using (integerWeakKernel)

open WeakKernel integerWeakKernel

-- Rows of A v = 0 written with the vector on the right.
Kills : ∀ {m n p} → Matrix m n → Matrix p n → Set
Kills A X = ∀ i j → sum (λ l → A j l ℤ.* X i l) ≡ + 0

private
  swap : ∀ {m n p} (A : Matrix m n) (X : Matrix p n) →
    (X · (A ᵀ)) ≋ (λ _ _ → + 0) → Kills A X
  swap A X h i j = trans (sum-cong-≋ (λ l → ZP.*-comm (A j l) (X i l))) (h i j)

  unswap : ∀ {m n p} (A : Matrix m n) (X : Matrix p n) →
    Kills A X → (X · (A ᵀ)) ≋ (λ _ _ → + 0)
  unswap A X h i j = trans (sum-cong-≋ (λ l → ZP.*-comm (X i l) (A j l))) (h i j)

rightKernel : ∀ {m n} → Matrix m n → Σ ℕ (λ k → Matrix k n)
rightKernel A = ker (A ᵀ)

rightKernel-sound : ∀ {m n} (A : Matrix m n) → Kills A (proj₂ (rightKernel A))
rightKernel-sound A = swap A _ (ker-zero (A ᵀ))

rightKernel-spans : ∀ {m n p} (A : Matrix m n) (X : Matrix p n) → Kills A X →
  ∃ λ (L : Matrix p (proj₁ (rightKernel A))) → (L · proj₂ (rightKernel A)) ≋ X
rightKernel-spans A X h = ker-fact (A ᵀ) X (unswap A X h)
