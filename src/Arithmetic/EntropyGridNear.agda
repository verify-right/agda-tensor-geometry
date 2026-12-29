{-# OPTIONS --safe --without-K #-}
-- Two vectors that both lie in the band [a z, a z + 1] at every coordinate are at distance at most d.
--
-- Statement.  If a z ≤ u z ≤ a z + 1 and a z ≤ v z ≤ a z + 1 for all z : Fin d, then
--   dist u v = Σ (u z ∸ v z) ≤ d.
-- With a z = ⌊N·m z/M⌋ (`Arithmetic.EntropyGrid.Round.rnd-lo`, `rnd-hi`) this bounds the number of unit moves
-- of `Arithmetic.EntropyTransport.transport` between the rounded vector and any other grid vector by d.
-- Proof idea.  Each term u z ∸ v z ≤ (a z + 1) ∸ a z = 1, and the sum of d ones is d.
module Arithmetic.EntropyGridNear where

open import Data.Nat.Base using (ℕ; zero; suc; _+_; _∸_; _≤_; s≤s; z≤n)
import Data.Nat.Properties as NP
open import Data.Fin.Base using (Fin) renaming (zero to fz; suc to fs)
open import Function.Base using (_∘_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong)
open import Arithmetic.MixedRadixGraph using (sum)
open import Arithmetic.EntropyGibbs using (sum-mono)
open import Arithmetic.EntropyTransport using (dist)

sum-ones : ∀ d → sum {d} (λ _ → 1) ≡ d
sum-ones zero = refl
sum-ones (suc d) = cong suc (sum-ones d)

band-dist : ∀ {d} (a u v : Fin d → ℕ)
  → (∀ z → a z ≤ u z) → (∀ z → u z ≤ a z + 1)
  → (∀ z → a z ≤ v z) → (∀ z → v z ≤ a z + 1)
  → dist u v ≤ d
band-dist {d} a u v lu hu lv hv = NP.≤-trans
  (sum-mono {f = λ z → u z ∸ v z} {g = λ _ → 1} one)
  (NP.≤-reflexive (sum-ones d))
  where
    one : ∀ z → u z ∸ v z ≤ 1
    one z = NP.≤-trans (NP.∸-mono (hu z) (lv z)) (NP.≤-reflexive (NP.m+n∸m≡n (a z) 1))
