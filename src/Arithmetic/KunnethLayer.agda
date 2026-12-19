{-# OPTIONS --safe --without-K #-}
-- The arithmetic shadow of the integral Künneth sequence, with its Tor term.
--
-- For finite p-primary modules M with exponents e₁,…,e_r and N with exponents f₁,…,f_s,
--     M ⊗ N ≅ ⊕_{i,j} ℤ/p^min(eᵢ,fⱼ)   and   Tor₁(M, N) ≅ ⊕_{i,j} ℤ/p^min(eᵢ,fⱼ),
-- so both have length Σ_{i,j} min(eᵢ, fⱼ) (`pairs`), computed here as a double sum over the exponent lists.
-- `Arithmetic.TorLayer` proves the one-factor case: `gcd-pow` gives the tensor order p^min(e,f), and
-- `tor-order` gives the Tor order p^min(e,f). This module adds the bookkeeping over the two lists and its
-- consequence for the Künneth sequence
--     0 → ⊕_{i+j=n} Hᵢ(X) ⊗ Hⱼ(Y) → H_n(X ⊗ Y) → ⊕_{i+j=n−1} Tor₁(Hᵢ(X), Hⱼ(Y)) → 0:
-- summed over all degrees the two outer terms have the same length, so
--     Σ_n length H_n(X ⊗ Y) = 2 · Σ_{i,j} min(eᵢ, fⱼ)                                   (`kunneth-total`).
-- The factor two is a statement about lengths only; it says nothing about the degrees in which the terms sit,
-- and nothing about whether the sequence splits (it splits non-naturally, which lengths cannot see).
--
-- What is assumed: the structure theorems that identify M ⊗ N and Tor₁(M, N) with those direct sums. They are not
-- proved here; only the one-factor orders are, in `Arithmetic.TorLayer`, and the general-group case is checked
-- numerically in `checks/check_kunneth_tor.py` (tensor lengths from Smith normal forms, Tor lengths by enumerating
-- kernels, against Σ_{i,j} min(eᵢ, fⱼ)).
-- Context: Theorem 6.1 of Albert–Dubut–Goubault, arXiv:2602.04425v1, and the classical algebraic Künneth theorem
-- (Weibel, *An Introduction to Homological Algebra*, Theorem 3.6.3).
module Arithmetic.KunnethLayer where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _+_; _*_; _⊓_)
import Data.Nat.Properties as NP
open import Data.Nat.Tactic.RingSolver using (solve-∀)
open import Data.List.Base using (List; []; _∷_)
open import Relation.Binary.PropositionalEquality as PE using (_≡_)
open import Arithmetic.TorLayer using (layer)

-- Σ_{i,j} min(eᵢ, fⱼ), the common length of M ⊗ N and of Tor₁(M, N).
pairs : List ℕ → List ℕ → ℕ
pairs [] fs = 0
pairs (e ∷ es) fs = layer e fs + pairs es fs

-- The double sum is symmetric in the two modules, as both terms are.
pairs-[] : ∀ es → pairs es [] ≡ 0
pairs-[] [] = PE.refl
pairs-[] (e ∷ es) = pairs-[] es

pairs-cons : ∀ es f fs → pairs es (f ∷ fs) ≡ layer f es + pairs es fs
pairs-cons [] f fs = PE.refl
pairs-cons (e ∷ es) f fs =
  PE.trans (PE.cong (λ t → ((f ⊓ e) + layer e fs) + t) (pairs-cons es f fs))
    (PE.trans (ac (f ⊓ e) (layer e fs) (layer f es) (pairs es fs))
      (PE.cong (λ t → (t + layer f es) + (layer e fs + pairs es fs)) (NP.⊓-comm f e)))
  where ac : ∀ a b c d → (a + b) + (c + d) ≡ (a + c) + (b + d)
        ac = solve-∀

pairs-comm : ∀ es fs → pairs es fs ≡ pairs fs es
pairs-comm es [] = PE.trans (pairs-[] es) PE.refl
pairs-comm es (f ∷ fs) = PE.trans (pairs-cons es f fs) (PE.cong (layer f es +_) (pairs-comm es fs))

-- Total length of the Künneth middle term, summed over all degrees: tensor part plus Tor part.
kunneth-total : ∀ es fs → pairs es fs + pairs es fs ≡ 2 * pairs es fs
kunneth-total es fs = PE.sym (PE.trans (PE.cong (pairs es fs +_) (NP.+-identityʳ (pairs es fs))) PE.refl)
