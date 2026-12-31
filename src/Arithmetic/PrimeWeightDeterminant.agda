{-# OPTIONS --safe --without-K #-}
-- Prime-weight form of the mixed edge determinant bound.
--
-- Let M be the mixed edge matrix of `Arithmetic.MixedEdgeDeterminant`, with
-- term scales a and vertex weights w that agree at visible endpoints, and an
-- injective vertex selection. If det M ≠ 0 and a natural number P divides
-- |det M|, then
--     P · |∏ w| ≤ volume(scaled rows).
-- In particular, for distinct primes p₁,…,p_s with p_i^(e_i) ∣ |det M|,
--     ∏ p_i^(e_i) · |∏ w| ≤ volume(scaled rows),
-- that is Σ e_i log p_i + log|∏ w| ≤ Σ_rows log(scaled ℓ¹ norm).
-- Proof. A divisor of a nonzero natural number is at most that number
-- (`Data.Nat.Divisibility.∣⇒≤`); multiply by |∏ w| and apply
-- `weighted-bound`. Coprimality of distinct prime powers gives the product
-- (`Arithmetic.WeightedMinorComparison.product-∣`).
-- This is the step "Σ_p log p · ord_p L ≤ log|L| ≤ 2H" of the common-scale
-- argument, stated with exact integers.
module Arithmetic.PrimeWeightDeterminant where

open import Data.Nat.Base as Nat using (ℕ; _*_; _≤_; _^_; NonZero)
import Data.Nat.Properties as N
open import Data.Nat.Divisibility using (_∣_; ∣⇒≤)
open import Data.Nat.Primality using (Prime)
open import Data.Integer.Base as Z using (ℤ; ∣_∣)
import Data.Integer.Properties as IP
open import Data.Fin.Base using (Fin)
open import Data.Vec.Base using (tabulate)
open import Data.List.Base using (List)
open import Data.List.Relation.Unary.All using (All)
open import Data.List.Relation.Unary.AllPairs using (AllPairs)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; _≢_)
open import Matrix.Base IP.+-*-semiring using (Matrix)
open import Matrix.IncidenceMinors using (Injection)
open import Matrix.Determinant IP.+-*-commutativeRing using (det; ∏)
open import Arithmetic.IncidenceMixture using (volume)
open import Arithmetic.MixedEdgeDeterminant using (mix; weighted-bound)
import Arithmetic.WeightedMinorComparison as WMC

private
  nonzero : ∀ {d : ℤ} → d ≢ Z.0ℤ → NonZero ∣ d ∣
  nonzero {Z.+ Nat.zero} h with h _≡_.refl
  ... | ()
  nonzero {Z.+ Nat.suc n} h = _
  nonzero {Z.-[1+ n ]} h = _

module _ {n m r : ℕ} (A : Matrix n m)
         (src dst : Fin m → Fin n → Fin r) (v : Fin n → Fin r)
         (a : Fin m → ℤ) (w : Fin n → ℤ)
         (left : ∀ i j l → v l ≡ src j i → w l ≡ a j)
         (right : ∀ i j l → v l ≡ dst j i → w l ≡ a j) where

  -- Row scaling by the term scales, as in `weighted-bound`.
  scaled : Matrix n m
  scaled i j = A i j Z.* a j

  divisor-bound : Injection v → det (mix A src dst v) ≢ Z.0ℤ →
    ∀ P → P ∣ ∣ det (mix A src dst v) ∣ →
    P * ∣ ∏ w ∣ ≤ volume (tabulate scaled)
  divisor-bound iv nz P dv = N.≤-trans
    (N.*-monoˡ-≤ ∣ ∏ w ∣ (∣⇒≤ {{nonzero nz}} dv))
    (weighted-bound A src dst v a w left right iv)

  prime-weight-bound : Injection v → det (mix A src dst v) ≢ Z.0ℤ →
    (e : ℕ → ℕ) {ps : List ℕ} → All Prime ps → AllPairs _≢_ ps →
    All (λ p → p ^ e p ∣ ∣ det (mix A src dst v) ∣) ps →
    WMC.∏ e ps * ∣ ∏ w ∣ ≤ volume (tabulate scaled)
  prime-weight-bound iv nz e {ps} pps dist ds =
    divisor-bound iv nz (WMC.∏ e ps) (WMC.product-∣ e pps dist ds)
