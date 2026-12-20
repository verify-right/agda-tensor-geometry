{-# OPTIONS --safe --without-K #-}
-- Nonvanishing in Eto, The Integers We Thought We Knew, Lemma A.14(i).
-- https://hexagonmath.org/pdf/2612.04265v1#page=46
open import Algebra.Bundles using (CommutativeRing)
module Arithmetic.FermionSplitWitness {c ℓ} (R : CommutativeRing c ℓ) where

open CommutativeRing R hiding (zero)
open import Arithmetic.FermionBasis using (Basis)
open import Arithmetic.FermionSplit R using (module Grade)
open import Arithmetic.FermionPrescribed using (occupying; vacating; toBasis)
open import Data.Nat.Base using (ℕ; _<_)
open import Data.Nat.Properties using (<⇒≤)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (Σ; _×_; _,_)
open import Relation.Nullary using (¬_)

-- Fix all spectator indices at a nonzero entry. Both witnesses use
-- the very same input mode. No decision procedure on coefficients is needed.
nonzero : ∀ {n k : ℕ} → 0 < k → k < n →
  (u : Fin n → Carrier) (i : Fin n) → ¬ (u i ≈ 0#) →
  (Σ (Basis n k) λ y → ¬ (Grade.A n k u i y y ≈ 0#)) ×
  (Σ (Basis n k) λ z → ¬ (Grade.B n k u i z z ≈ 0#))
nonzero {n} {k} positive below u i nz
  with toBasis (vacating i below) | toBasis (occupying i positive (<⇒≤ below))
... | y , e | z , h =
  (y , (λ p → nz (trans (sym (Grade.read-A n k u i y e)) p))) ,
  (z , (λ p → nz (trans (sym (Grade.read-B n k u i z h)) p)))
