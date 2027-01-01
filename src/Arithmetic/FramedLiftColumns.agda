{-# OPTIONS --safe --without-K #-}
-- The least column budgets for `FramedLiftResponse.Lift.Budgeted`, with their rounding error.
--
-- The hypothesis `Columns` reads (S_i)^L ≤ 2^{c₀ i}, where S_i = Σ_j |V(j,i)|·2^{u_j}. In units of (log 2)/L this is
-- the rational condition Σ_j |v_ji| e^{−h_j} ≤ e^{c_i} with h_j = −u_j·log 2 and c_i = (c₀ i/L)·log 2, on the grid
-- of step (log 2)/L. The budget c₀ i = ⌈log₂ S_i^L⌉ satisfies `Columns` (`columns`), is the least one that does
-- (`least`), and errs by less than one grid step: if c₀ i = c + 1 then 2^c < S_i^L (`sharp`), i.e.
--     L·log₂ S_i ≤ c₀ i < L·log₂ S_i + 1.
module Arithmetic.FramedLiftColumns where

open import Data.Nat.Base as ℕ using (ℕ; suc; _^_; _≤_; _<_)
import Data.Nat.Properties as NP
open import Data.Nat.Logarithm using (⌈log₂_⌉; ⌈log₂⌉-mono-≤; ⌈log₂2^n⌉≡n; n≤2^⌈log₂n⌉)
open import Data.Fin.Base using (Fin)
open import Data.Integer.Base as Z using (ℤ; ∣_∣; +_)
open import Relation.Binary.PropositionalEquality using (_≡_; subst)
open import Algebra.Bundles using (CommutativeRing)
import Data.Integer.Properties as IP
open import Matrix.Base (CommutativeRing.semiring IP.+-*-commutativeRing) using (Matrix)
open import Arithmetic.MinorProductBound using (sumN)

module _ {r m : ℕ} (V : Matrix r m) (u : Fin r → ℕ) (L : ℕ) where

  S : Fin m → ℕ
  S i = sumN (λ j → ∣ V j i Z.* + (2 ^ u j) ∣)

  c₀ : Fin m → ℕ
  c₀ i = ⌈log₂ (S i ^ L) ⌉

  columns : ∀ i → S i ^ L ≤ 2 ^ c₀ i
  columns i = n≤2^⌈log₂n⌉ (S i ^ L)

  least : ∀ i c → S i ^ L ≤ 2 ^ c → c₀ i ≤ c
  least i c le = subst (c₀ i ≤_) (⌈log₂2^n⌉≡n c) (⌈log₂⌉-mono-≤ le)

  sharp : ∀ i c → c₀ i ≡ suc c → 2 ^ c < S i ^ L
  sharp i c eq = NP.≰⇒> (λ le → NP.1+n≰n (subst (_≤ c) eq (least i c le)))
