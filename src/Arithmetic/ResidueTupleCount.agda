{-# OPTIONS --safe --without-K #-}
-- Residue decomposition as a counting bound (C2 plan, Lemma 6 and the first step of Lemma B,
-- fermionic-state-count-C2-reviewed.md §3 and §5): with m = m'+1 and h = g²,
--
--   D(n·m, m²·h) ≤ #{(T₀,…,T_{m−1}) ∈ State n^m : Σⱼ energy Tⱼ ≤ m·h + (m−1)·g}.
--
-- The map is `unsection`, which is injective (`section-unsection`); the energy bound is
-- `ResidueDecomposition.residue-bound-gen`.  g = 1 is Arithmetic.FermionCrudeUpper.
module Arithmetic.ResidueTupleCount where

open import Arithmetic.FermionBasis using (State)
open import Arithmetic.FermionEnergy using (energy; allStates; all-complete; sound; enumerate)
open import Arithmetic.FermionStateCount using (D; Unique-enumerate)
open import Arithmetic.ListCardinality using (tuples; Within; ∈-tuples; length-inj)
open import Arithmetic.ResidueDecomposition using (unsection; section-unsection; residue-bound-gen)
open import Arithmetic.ResidueInjection using (sum; section)
open import Arithmetic.TupleChernoff using (tupleCount)
open import Data.Nat.Base using (ℕ; suc; _+_; _*_; _≤_)
open import Data.Nat.Properties using (_≤?_; ≤-refl)
open import Data.List.Base using (filter)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Membership.Propositional.Properties using (∈-filter⁺)
open import Data.Vec.Base using (Vec; []; _∷_; map; replicate)
open import Relation.Binary.PropositionalEquality using (_≡_; cong; trans; sym)

private
  within-all : ∀ {n m} (v : Vec (State n) m) → Within v (replicate m (allStates n))
  within-all []      = Within.[]
  within-all (x ∷ v) = all-complete x Within.∷ within-all v

D≤tupleCount-gen : ∀ n m' g →
  D (n * suc m') (suc m' * (suc m' * (g * g))) ≤ tupleCount (suc m') n (suc m' * (g * g) + m' * g)
D≤tupleCount-gen n m' g =
  length-inj {f = unsection n (suc m')} inj (Unique-enumerate (n * suc m') H) sub
  where
  H = suc m' * (suc m' * (g * g))
  inj : ∀ {x y} → unsection n (suc m') x ≡ unsection n (suc m') y → x ≡ y
  inj {x} {y} eq = trans (sym (section-unsection n (suc m') x))
                     (trans (cong section eq) (section-unsection n (suc m') y))
  sub : ∀ {z} → z ∈ enumerate {n * suc m'} H
      → unsection n (suc m') z ∈ filter (λ v → sum (map energy v) ≤? (suc m' * (g * g) + m' * g)) (tuples (replicate (suc m') (allStates n)))
  sub {z} z∈ = ∈-filter⁺ (λ v → sum (map energy v) ≤? (suc m' * (g * g) + m' * g))
                 (∈-tuples (within-all (unsection n (suc m') z)))
                 (residue-bound-gen n m' g z (sound {n * suc m'} H z z∈) ≤-refl)
