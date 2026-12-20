{-# OPTIONS --safe --without-K #-}
-- Which kernel cancellation law applies to a cleared Wick matching.
--
-- A field of mode m has doubled energy 2m + 1. Let two normal-ordered words
-- have doubled energies u and v. A partial Wick matching of them has pole
-- order p (a matched pair of modes i, j contributes i + j + 1) and leaves
-- unmatched fields of total doubled energy r. Every field is either matched
-- or unmatched, so with w = u + v
--
--   2p + r = w.
--
-- For two nonempty words of equal length w is even and positive, and the
-- clearing exponent L is defined by w = 2(L + 1). Then
--
--   r = 0  ⇒  p = L + 1   (`full-order`),
--   r > 0  ⇒  p ≤ L       (`partial-order`).
--
-- Multiplying the kernel (1 - X)^(-p) by (1 - X)^L therefore either leaves
-- one pole or clears them all. Accordingly the cleared forward minus reverse
-- coefficient Δ^L F p s - Δ^L R p s is 1 by `FermionKernel.full-delta` or
-- 0 by `FermionKernel.partial-cancellation`, at every integer s
-- (`cleared-coefficient`).
--
-- The two equations are hypotheses here; the lemmas use only the total w,
-- so a client instantiates w := u + v. The matching proof that establishes
-- the equations is not formalized.
--
-- Source: `full-order` and `partial-order` are the arithmetic cores of
-- `Matching.poleOrder_eq_of_residual_nil` and
-- `Matching.poleOrder_le_of_residual_ne_nil`, which combine
-- `Matching.twice_poleOrder_add_residual` with `order a b = (a + b)/2 - 1`:
-- https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/LinearAlgebra/SpectralBooks/Fermion/WickPoles.lean
-- https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/LinearAlgebra/SpectralBooks/Fermion/FermionFactor.lean
-- The Lean residual condition `residual ≠ []` is equivalent to r > 0
-- because every field has positive doubled energy. `cleared-coefficient` is
-- the kernel step of `Matching.eventually_clear_of_coeff`, before the
-- product with the residual polynomial and the limit in the cutoff:
-- https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/LinearAlgebra/SpectralBooks/Fermion/WickClearMatching.lean
module Arithmetic.FermionPoleBudget where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _≤_; _<_; z<s)
import Data.Nat.Properties as ℕP
open import Data.Nat.GeneralisedArithmetic using (iterate)
open import Data.Integer.Base using (ℤ; _-_; 0ℤ; 1ℤ)
open import Data.Integer.Properties using (+-inverseʳ)
open import Relation.Binary.PropositionalEquality
  using (_≡_; refl; sym; trans; cong; subst)
open import Arithmetic.FermionKernel using (F; R; Δ; full-delta; partial-cancellation)

------------------------------------------------------------------------
-- The pole budget

-- A complete matching keeps every pole: p = L + 1.
full-order : ∀ {w p r L} → w ≡ 2 ℕ.* suc L → 2 ℕ.* p ℕ.+ r ≡ w → r ≡ 0 → p ≡ suc L
full-order {p = p} {L = L} e₁ e₂ refl =
  ℕP.*-cancelˡ-≡ p (suc L) 2 (trans (sym (ℕP.+-identityʳ (2 ℕ.* p))) (trans e₂ e₁))

-- An incomplete matching loses at least one pole: p ≤ L.
partial-order : ∀ {w p r L} → w ≡ 2 ℕ.* suc L → 2 ℕ.* p ℕ.+ r ≡ w → 0 < r → p ≤ L
partial-order {p = p} {L = L} e₁ e₂ r>0 = ℕP.≤-pred (ℕP.*-cancelˡ-< 2 p (suc L)
  (subst (2 ℕ.* p <_) (trans e₂ e₁) (ℕP.m<m+n (2 ℕ.* p) r>0)))

------------------------------------------------------------------------
-- The cleared coefficient

-- The indicator of an empty residual: 1 if r = 0, else 0.
empty-residual : ℕ → ℤ
empty-residual zero    = 1ℤ
empty-residual (suc _) = 0ℤ

full-clear : ∀ {w p r L} → w ≡ 2 ℕ.* suc L → 2 ℕ.* p ℕ.+ r ≡ w → r ≡ 0 →
             ∀ s → iterate Δ (F p) L s - iterate Δ (R p) L s ≡ 1ℤ
full-clear {w} {p} {r} {L} e₁ e₂ r≡0 s =
  subst (λ k → iterate Δ (F k) L s - iterate Δ (R k) L s ≡ 1ℤ)
        (sym (full-order {w} {p} {r} {L} e₁ e₂ r≡0)) (full-delta L s)

partial-clear : ∀ {w p r L} → w ≡ 2 ℕ.* suc L → 2 ℕ.* p ℕ.+ r ≡ w → 0 < r →
                ∀ s → iterate Δ (F p) L s - iterate Δ (R p) L s ≡ 0ℤ
partial-clear {w} {p} {r} {L} e₁ e₂ r>0 s =
  trans (cong (_- iterate Δ (R p) L s)
              (partial-cancellation L p (partial-order {w} {p} {r} {L} e₁ e₂ r>0) s))
        (+-inverseʳ (iterate Δ (R p) L s))

-- Both branches: the cleared coefficient is 1 for r = 0 and 0 for r > 0.
cleared-coefficient : ∀ {w p r L} → w ≡ 2 ℕ.* suc L → 2 ℕ.* p ℕ.+ r ≡ w →
                      ∀ s → iterate Δ (F p) L s - iterate Δ (R p) L s ≡ empty-residual r
cleared-coefficient {w} {p} {zero}  {L} e₁ e₂ = full-clear {w} {p} {0} {L} e₁ e₂ refl
cleared-coefficient {w} {p} {suc r} {L} e₁ e₂ = partial-clear {w} {p} {suc r} {L} e₁ e₂ z<s
