{-# OPTIONS --safe --without-K #-}
-- Finite forms of Eto, The Integers We Thought We Knew, Lemma A.2.
-- https://hexagonmath.org/pdf/2612.04265v1#page=43
module Arithmetic.RationalLevel where

open import Data.Nat.Base using (ℕ; suc; _*_)
open import Data.Integer.Base using (+_)
import Data.Integer.Properties as IP
import Data.Rational.Properties as Q
open import Data.List.Base using (_∷_; []; length; _++_)
open import Data.Fin.Base using (Fin; zero; toℕ)
open import Data.Unit.Base using (tt)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong; subst)
open import Algebra.Bundles using (CommutativeRing)
private
  R = Q.+-*-commutativeRing
  S = CommutativeRing.commutativeSemiring R
open import Tensor.Finite S using (Tensor; Index)
open import Tensor.Restriction S using (Restricts; restricts-congʳ)
open import Tensor.Legwise using (module Ops)
open Ops S using (power)
open import Tensor.Decomposition (CommutativeRing.commutativeSemiring IP.+-*-commutativeRing)
  using (_∷_) renaming (Pure to Weights)
open import Arithmetic.CrossingRoute S using (slices)
open import Arithmetic.CopyRestriction S using (⟨_⟩⊗_)
open import Arithmetic.RationalBini using (nodes; size; separated; units)
open import Arithmetic.LevelRestriction R using (Bounded; total; keep; level; module Grid)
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

open import Data.Product.Base using (_,_)
open import Arithmetic.RestrictionPower S using (power-cong)

private
  pad : ∀ {ds} ss → Weights ds → Weights (ss ++ ds)
  pad [] W = W
  pad (_ ∷ ss) W = (λ _ → + 0) ∷ pad ss W

  bounded : ∀ {ds d} ss (W : Weights ds) (T : Index ss → Tensor ds) →
    (∀ y → Bounded d W (T y)) → Bounded d (pad ss W) (slices ss T)
  bounded [] W T h = h tt
  bounded (_ ∷ ss) W T h (i , x)
    rewrite IP.+-identityˡ (total (pad ss W) x) =
    bounded ss W (λ y → T (i , y)) (λ y → h (i , y)) x

  padded : ∀ {ds} ss (W : Weights ds) (T : Index ss → Tensor ds) → ∀ x →
    level (pad ss W) (+ 0) (slices ss T) x ≡ slices ss (λ y → level W (+ 0) (T y)) x
  padded [] W T x = refl
  padded (_ ∷ ss) W T (i , x) rewrite IP.+-identityˡ (total (pad ss W) x) =
    padded ss W (λ y → T (i , y)) x

-- At zero level the auxiliary label may span every leg. Its cost per
-- power vanishes. The first, nonzero level uses the smaller subset above.
zero-slices : ∀ {a ds} ss D (W : Weights (a ∷ ds)) (T : Index ss → Tensor (a ∷ ds)) →
  (∀ y → Bounded (suc D) W (T y)) → ∀ k →
  Restricts (⟨ suc (k * D) ⟩⊗ power (slices ss T) k)
    (power (slices ss (λ y → level W (+ 0) (T y))) k)
zero-slices [] D W T h k = zero-power D W (T tt) (h tt) k
zero-slices (a ∷ ss) D W T h k = restricts-congʳ (power-cong (padded (a ∷ ss) W T) k)
  (zero-power D (pad (a ∷ ss) W) (slices (a ∷ ss) T) (bounded (a ∷ ss) W T h) k)
