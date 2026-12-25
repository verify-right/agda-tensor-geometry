{-# OPTIONS --safe --without-K #-}
-- Complete contractions of fermion words with the kernel `kernelNumerator`.
--
-- For words l r : Fin n → ℕ of occupation indices,
--
--   fermion-full : fullSum kernelNumerator (word l) (word r)
--                    ≡ alt (tri n + Σ l) · det [C(l i + r j, l i)]_{i,j<n}
--
-- The kernel `kernelNumerator i j = (-1)^i C(i+j, i)` has a row factor (-1)^(l i); pulling the
-- factors out of the determinant (`Matrix.Determinant.det-row-scale`) leaves the Pascal-type
-- minor, and ∏ (-1)^(l i) = (-1)^(Σ l). Combined with `Algebra.WickFullContraction.full-det`.
--
-- Source: Lean `Fermion.fullContractions_kernelNumerator` (openai_math
-- `lean/OAI/LinearAlgebra/SpectralBooks/Fermion/WickDeterminant.lean`,
-- https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/LinearAlgebra/SpectralBooks/Fermion/WickDeterminant.lean).
-- Differences: the Lean statement takes finite sets I, J with |J| = |I| and their sorted lists, and
-- concludes `pairing I J = (-1)^(C(|I|,2) + Σ I) · stateMinor C(i+j,i) I J`. Here the words are
-- arbitrary index functions (sorting is the special case l = orderEmbOfFin I); the right-hand side is
-- the explicit determinant, so `stateMinor` and `pairing` need no counterpart.
module Arithmetic.FermionFullContraction where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc)
open import Data.Fin.Base using (Fin)
import Data.Fin.Base as Fin
open import Data.Integer.Base as ℤ using (ℤ; +_; 1ℤ)
import Data.Integer.Properties as ℤP
open import Relation.Binary.PropositionalEquality as P using (_≡_; refl; cong; cong₂; trans; sym)
open import Algebra.WickFullContraction ℤP.+-*-commutativeRing {α = ℕ} using (fullSum; full-det; word; tri)
open import Algebra.Wick using (CentralEmbedding; module Algebra)
import Algebra.Bundles as B
open import Matrix.Determinant ℤP.+-*-commutativeRing using (det; det-row-scale; ∏)
open import Probability.FixedWeight using (choose)
open import Probability.FactorialInversion using (alt)
open import Arithmetic.FermionContraction using (kernelNumerator)
open import Arithmetic.FermionPascal using (alt-+)


-- Σ l = l 0 + l 1 + ⋯ + l (n-1)
Σℕ : ∀ {n} → (Fin n → ℕ) → ℕ
Σℕ {zero}  l = 0
Σℕ {suc n} l = l Fin.zero ℕ.+ Σℕ (λ i → l (Fin.suc i))

-- Pascal-type entries C(i + j, i)
pascal : ℕ → ℕ → ℤ
pascal i j = + choose (i ℕ.+ j) i

∏-alt : ∀ {n} (l : Fin n → ℕ) → ∏ (λ i → alt (l i)) ≡ alt (Σℕ l)
∏-alt {zero}  l = refl
∏-alt {suc n} l = trans (cong (alt (l Fin.zero) ℤ.*_) (∏-alt (λ i → l (Fin.suc i)))) (sym (alt-+ (l Fin.zero) _))

private
  module ℤR = B.CommutativeRing ℤP.+-*-commutativeRing

  S : CentralEmbedding ℤP.+-*-commutativeRing ℤR.ring
  S = record { ι = λ s → s ; ι-cong = λ e → e ; ι-+ = λ _ _ → refl ; ι-* = λ _ _ → refl
             ; ι-0 = refl ; ι-1 = refl ; central = λ s e → ℤR.*-comm s e }

  open Algebra ℤP.+-*-commutativeRing ℤR.ring S using (sp)

  sp≡alt : ∀ k → sp k ≡ alt k
  sp≡alt zero    = refl
  sp≡alt (suc k) = cong ℤ.-_ (sp≡alt k)

-- Complete contractions with the kernel (-1)^i C(i+j, i): a signed Pascal-type minor.
fermion-full : ∀ n (l r : Fin n → ℕ) →
  fullSum kernelNumerator (word l) (word r) ≡ alt (tri n ℕ.+ Σℕ l) ℤ.* det (λ i j → pascal (l i) (r j))
fermion-full n l r = trans (full-det n kernelNumerator l r)
  (trans (cong₂ ℤ._*_ (sp≡alt (tri n)) detκ)
         (trans (sym (ℤP.*-assoc (alt (tri n)) (alt (Σℕ l)) (det P′)))
                (cong (ℤ._* det P′) (sym (alt-+ (tri n) (Σℕ l))))))
  where
  P′ : Fin n → Fin n → ℤ
  P′ i j = pascal (l i) (r j)
  detκ : det (λ i j → kernelNumerator (l i) (r j)) ≡ alt (Σℕ l) ℤ.* det P′
  detκ = trans (det-row-scale (λ i → alt (l i)) P′) (cong (ℤ._* det P′) (∏-alt l))
