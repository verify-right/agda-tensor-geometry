{-# OPTIONS --safe --without-K #-}
-- Finite forms of Eto, The Integers We Thought We Knew, Lemma A.2.
-- https://hexagonmath.org/pdf/2612.04265v1#page=43
module Arithmetic.RationalLevel where

open import Data.Nat.Base using (ℕ; suc; _*_)
open import Data.Integer.Base using (+_)
import Data.Integer.Properties as IP
import Data.Rational.Properties as Q
open import Data.List.Base using (_∷_; []; length)
open import Data.Fin.Base using (Fin; zero; toℕ)
open import Data.Unit.Base using (tt)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; subst)
open import Algebra.Bundles using (CommutativeRing)
private
  R = Q.+-*-commutativeRing
  S = CommutativeRing.commutativeSemiring R
open import Tensor.Finite S using (Tensor; Index)
open import Tensor.Restriction S using (Restricts; restricts-congʳ)
open import Tensor.Legwise using (module Ops)
open Ops S using (power)
open import Tensor.Decomposition (CommutativeRing.commutativeSemiring IP.+-*-commutativeRing)
  using () renaming (Pure to Weights)
open import Arithmetic.CrossingRoute S using (slices)
open import Arithmetic.CopyRestriction S using (⟨_⟩⊗_)
open import Arithmetic.RationalBini using (nodes; size; separated; units)
open import Arithmetic.LevelRestriction R using (Bounded; level; module Grid)
open import Arithmetic.LevelPower R using (weights; bounded-power; level-power)

-- The shared label is absent from the spectator prefix ss.
select : ∀ {a ds} ss d (W : Weights (a ∷ ds)) (T : Index ss → Tensor (a ∷ ds)) →
  (∀ y → Bounded d W (T y)) → (k : Fin d) →
  Restricts (slices ss (λ y → ⟨ d ⟩⊗ T y))
            (slices ss (λ y → level W (+ toℕ k) (T y)))
select ss d W T h k = go (size d) h k
  where
  go : ∀ {b} → length (nodes d) ≡ b → (∀ y → Bounded b W (T y)) → (i : Fin b) →
    Restricts (slices ss (λ y → ⟨ b ⟩⊗ T y))
              (slices ss (λ y → level W (+ toℕ i) (T y)))
  go refl = Grid.restrict-level (nodes d) (separated d) (units d) ss W T

-- D bounds the total weight on support. The overhead grows linearly
-- even though the active alphabets grow exponentially.
zero-power : ∀ {a ds} D (W : Weights (a ∷ ds)) (T : Tensor (a ∷ ds)) →
  Bounded (suc D) W T → ∀ k →
  Restricts (⟨ suc (k * D) ⟩⊗ power T k) (power (level W (+ 0) T) k)
zero-power D W T h k = restricts-congʳ (level-power D W T h k)
  (select [] (suc (k * D)) (weights W k) (λ _ → power T k)
    (λ _ → bounded-power D W T h k) zero)
