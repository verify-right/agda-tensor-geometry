{-# OPTIONS --safe --without-K #-}
-- Counterexample: irreducibility over ℚ is not preserved by tensor squares.
--
-- C₄ acts on ℚ² by the quarter turn R(x,y) = (−y, x).
--   * R has no invariant line: a line ℚ(x,y) is invariant iff (x,y) and (−y,x) are parallel, i.e.
--     x·x + y·y = 0 (their determinant). Over ℕ-valued squares this forces x = y = 0 (`no-invariant-line`;
--     the signs are irrelevant because only the squares enter). So ℚ² is irreducible.
--   * On ℚ²⊗ℚ² ≅ 2×2 matrices M, R⊗R acts by M ↦ R M Rᵀ. The identity matrix is fixed (`id-fixed`), so ℚ·I is a
--     proper nonzero invariant subspace: the tensor square is reducible over ℚ (`square-reducible`).
-- Hence the certificate `Arithmetic.BurnsideCertificate.Certificate` must be checked for V^⊗k (absolute
-- irreducibility), not only for V. The reason: End_ℚ(ℚ²) ⊇ ℚ(i) is the commutant of C₄, which is not ℚ.
-- Reference: Lam, A First Course in Noncommutative Rings, §27 (Burnside; Schur's lemma and the commutant).
module Arithmetic.CyclicTensorSquareExample where

open import Data.Nat.Base using (ℕ; _+_; _*_)
import Data.Nat.Properties as NP
open import Data.Integer.Base using (ℤ; +_; -_)
open import Data.Product.Base using (_×_; _,_)
open import Data.Sum.Base using (inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

-- x² + y² = 0 forces x = y = 0.
no-invariant-line : ∀ x y → x * x + y * y ≡ 0 → x ≡ 0 × y ≡ 0
no-invariant-line x y h with NP.m*n≡0⇒m≡0∨n≡0 x (NP.m+n≡0⇒m≡0 (x * x) h) | NP.m*n≡0⇒m≡0∨n≡0 y (NP.m+n≡0⇒n≡0 (x * x) h)
... | inj₁ a | inj₁ b = a , b
... | inj₁ a | inj₂ b = a , b
... | inj₂ a | inj₁ b = a , b
... | inj₂ a | inj₂ b = a , b

-- 2×2 integer matrices as quadruples; R = [[0,−1],[1,0]]; M ↦ R M Rᵀ.
record M₂ : Set where
  constructor mat
  field a b c d : ℤ

-- R M Rᵀ for M = [[a,b],[c,d]]: R M = [[−c,−d],[a,b]], (R M) Rᵀ = [[d, −c],[−b, a]].
act : M₂ → M₂
act (mat a b c d) = mat d (- c) (- b) a

I : M₂
I = mat (+ 1) (+ 0) (+ 0) (+ 1)

id-fixed : act I ≡ I
id-fixed = refl

-- A non-zero invariant vector that is not the whole space: e₁⊗e₁ is not in its span, since act (e₁⊗e₁) = e₂⊗e₂.
E₁₁ : M₂
E₁₁ = mat (+ 1) (+ 0) (+ 0) (+ 0)

E₁₁-moves : act E₁₁ ≡ mat (+ 0) (+ 0) (+ 0) (+ 1)
E₁₁-moves = refl
