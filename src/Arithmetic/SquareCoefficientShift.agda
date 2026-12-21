{-# OPTIONS --safe --without-K #-}
-- The shifted residual whose constant term is a pair of q²-wires.
--
-- SquareLeadingTerm.leading says that the coefficient of ε^(6n²) in the
-- filtered centre sum is a product of two output deltas. This module does not
-- recompute that sum. It takes the equality of coefficient 6n² with a supplied
-- value, a vanishing below 6n², and a degree bound, and applies
-- SquareResidual. The constant term of the residual is that value. When the
-- value is the product of two identity entries on a paired alphabet of size
-- q², SquareWireDelta.I-combine factors each entry into a pair of component
-- deltas.
--
-- Off either diagonal, SquareOffDiagonal sends the supply entry to zero, and
-- the residual constant term is zero with it. The full interchange that
-- identifies every coefficient with the filtered sum is not done here.
--
-- The endpoints consumed by Arithmetic.RationalBini.rational-bini are the
-- shift `cutoff n` and the residual degree D in `Lt (cutoff n + suc D)`.
-- rational-bini asks for propositional equality of the constant term with the
-- target; the identity proved here is the ring setoid equality.
--
-- Eto, Theorem 7.8, the coefficient shift before the rational Bini step.
-- https://hexagonmath.org/pdf/2612.04265v1#page=33
open import Algebra.Bundles using (CommutativeRing)
module Arithmetic.SquareCoefficientShift {c ℓ} (R : CommutativeRing c ℓ) where

open CommutativeRing R using (Carrier; _≈_; _*_; 0#; refl; trans; *-cong)
open import Data.Nat.Base using (ℕ; suc; _+_) renaming (_*_ to _ℕ*_)
open import Data.Fin.Base using (Fin; combine)
open import Relation.Binary.PropositionalEquality using (_≢_)
open import Matrix.Base (CommutativeRing.semiring R) using (Matrix; I)
open import Data.List.Base using (replicate; _++_)
open import Polynomial.ListRing R using (Poly; coeff; _≈ₚ_)
open import Polynomial.UnitNodeVanishing R using (Lt)
open import Arithmetic.SquareResidual R using (Below; residual; residual-degree; residual-constant; residual-shift)
open import Arithmetic.PolynomialShift R using (ev0)
open import Arithmetic.SquareWireDelta (CommutativeRing.semiring R) using (I-combine)
open import Arithmetic.SquareWireSupply (CommutativeRing.semiring R) using (supply-entry)
open import Arithmetic.SquareOffDiagonal (CommutativeRing.semiring R) using (supply-off-left; supply-off-right)

-- Degree of the leading square term.
cutoff : ℕ → ℕ
cutoff n = 6 ℕ* n ℕ* n

-- Two identity wires on alphabets of size q², factored onto the components.
paired-wires : ∀ {q} (a c a′ c′ b d b′ d′ : Fin q) →
  I (combine a a′) (combine c c′) * I (combine b b′) (combine d d′)
    ≈ (I a c * I a′ c′) * (I b d * I b′ d′)
paired-wires a c a′ c′ b d b′ d′ =
  *-cong (I-combine a c a′ c′) (I-combine b d b′ d′)

shifted-degree : ∀ n D p → Lt (cutoff n + suc D) p → Lt (suc D) (residual (cutoff n) p)
shifted-degree n D p = residual-degree (cutoff n) D p

shifted-constant : ∀ n p wire → coeff p (cutoff n) ≈ wire →
  ev0 (residual (cutoff n) p) ≈ wire
shifted-constant n p wire eq = trans (residual-constant (cutoff n) p) eq

shifted-equation : ∀ n p → Below (cutoff n) p →
  p ≈ₚ replicate (cutoff n) 0# ++ residual (cutoff n) p
shifted-equation n p = residual-shift (cutoff n) p

-- The constant term is the factored pair of wires.
constant-wires : ∀ n {q} p (a c a′ c′ b d b′ d′ : Fin q) →
  coeff p (cutoff n) ≈ I (combine a a′) (combine c c′) * I (combine b b′) (combine d d′) →
  ev0 (residual (cutoff n) p)
    ≈ (I a c * I a′ c′) * (I b d * I b′ d′)
constant-wires n p a c a′ c′ b d b′ d′ eq =
  trans (shifted-constant n p _ eq) (paired-wires a c a′ c′ b d b′ d′)

-- A mismatched first label makes the residual constant term zero.
off-left-constant : ∀ n {q L} (C : Matrix q q) {h h′ : Fin q} → h ≢ h′ →
  (k k′ : Fin q) (ℓ ℓ′ m m′ ℓ₀ m₀ : Fin L) (p : Poly) →
  coeff p (cutoff n) ≈ supply-entry C h h′ k k′ ℓ ℓ′ m m′ ℓ₀ m₀ →
  ev0 (residual (cutoff n) p) ≈ 0#
off-left-constant n C h≢ k k′ ℓ ℓ′ m m′ ℓ₀ m₀ p eq =
  trans (residual-constant (cutoff n) p)
        (trans eq (supply-off-left C h≢ k k′ ℓ ℓ′ m m′ ℓ₀ m₀))

off-right-constant : ∀ n {q L} (C : Matrix q q) (h h′ : Fin q) {k k′ : Fin q} → k ≢ k′ →
  (ℓ ℓ′ m m′ ℓ₀ m₀ : Fin L) (p : Poly) →
  coeff p (cutoff n) ≈ supply-entry C h h′ k k′ ℓ ℓ′ m m′ ℓ₀ m₀ →
  ev0 (residual (cutoff n) p) ≈ 0#
off-right-constant n C h h′ k≢ ℓ ℓ′ m m′ ℓ₀ m₀ p eq =
  trans (residual-constant (cutoff n) p)
        (trans eq (supply-off-right C h h′ k≢ ℓ ℓ′ m m′ ℓ₀ m₀))
