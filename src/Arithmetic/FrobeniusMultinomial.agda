{-# OPTIONS --safe --without-K #-}
-- Frobenius multinomial divisibility: for a prime p, q = p^v and a list d of natural numbers with
-- sum q and at least two positive entries, p divides the multinomial coefficient q!/∏ dᵢ!
-- (`frobenius-multinomial`).  Imports no ATG module.
--
-- Proof.  (1) For 0 < m < p^v, p ∣ C(p^v, m) (`prime-power-binomial`): factorize m = p^e·u with p ∤ u
-- and apply `Algebra.PrimePowerBinomial.prime-divides-choose` (agda-polynomial-algebra).
-- (2) Induct on the iterated-choose definition `Arithmetic.Multinomial.multinomial`: a leading 0 is
-- skipped; a leading m > 0 leaves a positive remainder, so 0 < m < p^v.
-- Reference: p ∣ C(p^v, m) for 0 < m < p^v is Lucas/Kummer; the multinomial form is the coefficient
-- reason for (x₁+…+x_k)^(p^v) ≡ Σ xᵢ^(p^v) (mod p), the Frobenius congruence of
-- `Algebra.Frobenius` (agda-polynomial-algebra).
open import Data.Nat.Base using (ℕ)
module Arithmetic.FrobeniusMultinomial (q : ℕ) where

open import Data.Nat.Base
open import Data.Nat.Properties
open import Data.Nat.Divisibility using (_∣_; ∣-trans; m∣m*n)
open import Data.Nat.Primality using (Prime)
open import Data.Nat.Combinatorics using (_C_)
open import Data.List.Base using (List; []; _∷_)
import Data.Integer.Properties as ℤP
open import Relation.Binary.PropositionalEquality
import Algebra.Frobenius ℤP.+-*-commutativeRing as Frobenius
open import Algebra.PrimePowerBinomial using (prime-divides-choose)
open import Arithmetic.Multinomial
open import NumberTheory.Valuation q using (p; Factorization; factorize; exponent; equation; coprime)

-- (k+1)·C(n+1,k+1) = (n+1)·C(n,k), an instance of `Algebra.Frobenius.absorption`, which needs no k ≤ n.
absorption : ∀ n k → k ≤ n → suc k * (suc n C suc k) ≡ suc n * (n C k)
absorption n k _ = Frobenius.absorption n k

-- p ∣ C(p^v, m) for 0 < m < p^v.
prime-power-binomial : Prime p → ∀ v m → 0 < m → m < p ^ v → p ∣ ((p ^ v) C m)
prime-power-binomial pp v m 0<m = prime-divides-choose pp v (exponent F) (equation F) (coprime F)
  where
  F : Factorization m
  F = factorize m {{>-nonZero 0<m}}

-- Number of positive entries.
positives : List ℕ → ℕ
positives [] = 0
positives (zero ∷ ms) = positives ms
positives (suc m ∷ ms) = suc (positives ms)

private
  positive⇒sum : ∀ ms → 1 ≤ positives ms → 0 < sum ms
  positive⇒sum (zero ∷ ms) h = positive⇒sum ms h
  positive⇒sum (suc m ∷ ms) h = s≤s z≤n

  C-zero : ∀ n → n C 0 ≡ 1
  C-zero n = *-cancelʳ-≡ _ 1 (0 ! * (n ∸ 0) !) {{0 !* (n ∸ 0) !≢0}}
    (trans (choose-factorial n 0 z≤n) (sym (trans (cong (1 *_) (*-identityˡ (n !))) (*-identityˡ (n !)))))
    where open import Data.Nat.Combinatorics using (_!*_!≢0)

-- p ∣ q!/∏ dᵢ! when q = p^v = Σ d and at least two entries are positive.
frobenius-multinomial : Prime p → ∀ v ds → sum ds ≡ p ^ v → 2 ≤ positives ds → p ∣ multinomial ds
frobenius-multinomial pp v [] _ ()
frobenius-multinomial pp v (zero ∷ ms) s≡ h =
  subst (p ∣_) (sym (trans (cong (_* multinomial ms) (C-zero (sum ms))) (+-identityʳ _)))
        (frobenius-multinomial pp v ms s≡ h)
frobenius-multinomial pp v (suc m ∷ ms) s≡ (s≤s h) =
  ∣-trans (subst (λ x → p ∣ (x C suc m)) (sym s≡) pb) (m∣m*n (multinomial ms))
  where
  pb : p ∣ (p ^ v C suc m)
  pb = prime-power-binomial pp v (suc m) (s≤s z≤n) (subst (suc m <_) s≡ (m<m+n (suc m) (positive⇒sum ms h)))
