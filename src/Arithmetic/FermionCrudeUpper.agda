{-# OPTIONS --safe --without-K #-}
module Arithmetic.FermionCrudeUpper where

-- Theorem 8 of the C2 plan (fermionic-state-count-C2-reviewed.md §3),
-- cleared and at a fixed number of modes n·m:
--
--   `crude-upper`  : 2 · D (n·m) (m²) ≤ 12^m          (m ≥ 1)
--   `D-sqrt-bound` : D (n·m) N ≤ 12^m                  whenever N ≤ m²,
--
-- the latter is D(N) ≤ 12^⌈√N⌉ for every N and every multiple n·m of modes.
-- Proof: `unsection` embeds the states of energy ≤ m² injectively into the
-- m-tuples of states on n modes (`section-unsection`).  By Lemma 6
-- (`ResidueDecomposition.residue-bound`) their total energy is ≤ 2m−1, and by
-- Lemma 7 (`TupleChernoff.tuple-bound`) there are at most 2^(2m−1)·3^m such
-- tuples, and 2·2^(2m−1)·3^m = 12^m.
--
-- The number of modes is fixed at n·m: the bound holds for every n, so no
-- monotonicity of D in the number of modes is used.  For a general mode count
-- k one would need k·m ≥ k padding of states.

open import Arithmetic.FermionBasis using (State)
open import Arithmetic.FermionEnergy using (energy; allStates; all-complete; sound; enumerate)
open import Arithmetic.FermionStateCount using (D; D-mono; D-zero; Unique-enumerate)
open import Arithmetic.ListCardinality using (tuples; Within; ∈-tuples; length-inj)
open import Arithmetic.ResidueDecomposition using (unsection; section-unsection; residue-bound)
open import Arithmetic.ResidueInjection using (sum; section)
open import Arithmetic.TupleChernoff using (tupleCount; tuple-bound)
open import Data.Nat.Base using (ℕ; zero; suc; _+_; _*_; _^_; _≤_)
open import Data.Nat.Properties using (_≤?_; ≤-trans; ≤-reflexive; ≤-refl; *-monoʳ-≤; m≤n*m; ^-distribˡ-+-*; ^-distribʳ-*; +-suc; ≤-antisym; m≤m+n; *-assoc)
open import Data.List.Base using (List; filter; length)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Membership.Propositional.Properties using (∈-filter⁺)
open import Data.Vec.Base using (Vec; []; _∷_; map; replicate)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong; trans; sym)

private
  within-all : ∀ {n m} (v : Vec (State n) m) → Within v (replicate m (allStates n))
  within-all []      = Within.[]
  within-all (x ∷ v) = all-complete x Within.∷ within-all v

  twelve : ∀ m → 2 * (2 ^ (suc m + m) * 3 ^ suc m) ≡ 12 ^ suc m
  twelve m =
    trans (sym (*-assoc 2 (2 ^ (suc m + m)) (3 ^ suc m)))
      (trans (cong (λ e → 2 ^ e * 3 ^ suc m) (sym (+-suc (suc m) m)))
        (trans (cong (_* 3 ^ suc m) (trans (^-distribˡ-+-* 2 (suc m) (suc m)) (sym (^-distribʳ-* (suc m) 2 2))))
               (sym (^-distribʳ-* (suc m) 4 3))))

-- D(m²) injects into the m-tuples of total energy ≤ 2m−1.
D≤tupleCount : ∀ n m' → D (n * suc m') (suc m' * suc m') ≤ tupleCount (suc m') n (suc m' + m')
D≤tupleCount n m' =
  length-inj {f = unsection n (suc m')} inj (Unique-enumerate (n * suc m') (suc m' * suc m')) sub
  where
  inj : ∀ {x y} → unsection n (suc m') x ≡ unsection n (suc m') y → x ≡ y
  inj {x} {y} eq = trans (sym (section-unsection n (suc m') x))
                     (trans (cong section eq) (section-unsection n (suc m') y))
  sub : ∀ {z} → z ∈ enumerate {n * suc m'} (suc m' * suc m')
      → unsection n (suc m') z ∈ filter (λ v → sum (map energy v) ≤? (suc m' + m')) (tuples (replicate (suc m') (allStates n)))
  sub {z} z∈ = ∈-filter⁺ (λ v → sum (map energy v) ≤? (suc m' + m')) (∈-tuples (within-all (unsection n (suc m') z)))
                 (residue-bound n m' z (sound {n * suc m'} (suc m' * suc m') z z∈) ≤-refl)

-- Theorem 8 (cleared): 2·D(m²) ≤ 12^m for m ≥ 1.
crude-upper : ∀ n m' → 2 * D (n * suc m') (suc m' * suc m') ≤ 12 ^ suc m'
crude-upper n m' =
  ≤-trans (*-monoʳ-≤ 2 (≤-trans (D≤tupleCount n m') (tuple-bound (suc m') n (suc m' + m'))))
          (≤-reflexive (twelve m'))

-- D(N) ≤ 12^m whenever N ≤ m², on n·m modes.
D-sqrt-bound : ∀ n m N → N ≤ m * m → D (n * m) N ≤ 12 ^ m
D-sqrt-bound n zero    zero    _ = ≤-reflexive (D-zero (n * zero))
D-sqrt-bound n (suc m') N N≤mm =
  ≤-trans (D-mono (n * suc m') N≤mm)
    (≤-trans (m≤m+n (D (n * suc m') (suc m' * suc m')) (D (n * suc m') (suc m' * suc m') + 0))
             (crude-upper n m'))
