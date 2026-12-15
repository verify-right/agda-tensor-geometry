{-# OPTIONS --safe --without-K #-}
-- Counterexamples for Lattice.Maps and Lattice.Valued on the chain (ℕ, max, min).
--  1. The doubling map n ↦ n + n is monotone but not a gap contraction:
--     it doubles the gap between 0 and 1.
--  2. The zero valuation is a valuation, but its `dist` is only a pseudometric:
--     dist 0 1 = 0 although 0 ≠ 1.
module Lattice.MapsExample where

open import Data.Nat.Base using (ℕ; zero; suc; _+_; _∸_; _⊓_; _≤_; z≤n; s≤s)
open import Data.Nat.Properties using (m≤n⇒m⊓n≡m; m⊓n≤n)
open import Data.Empty using (⊥)
open import Relation.Nullary using (¬_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; subst)
open import Lattice.ValuedExample using (L; chain)
import Lattice.Valued L as V
import Lattice.Maps L L as M
import Relation.Binary.Lattice.Bundles as B

-- The order of L is a ≡ a ⊓ b; convert to and from the usual order on ℕ.
toℕ≤ : ∀ {a b} → B.Lattice._≤_ L a b → a ≤ b
toℕ≤ {a} {b} h = subst (_≤ b) (sym h) (m⊓n≤n a b)

fromℕ≤ : ∀ {a b} → a ≤ b → B.Lattice._≤_ L a b
fromℕ≤ h = sym (m≤n⇒m⊓n≡m h)

------------------------------------------------------------------------
-- (1) Monotone but not a gap contraction

double : ℕ → ℕ
double n = n + n

double-mono : ∀ {a b} → B.Lattice._≤_ L a b → B.Lattice._≤_ L (double a) (double b)
double-mono h = fromℕ≤ (+-mono-≤′ (toℕ≤ h) (toℕ≤ h))
  where open import Data.Nat.Properties using () renaming (+-mono-≤ to +-mono-≤′)

-- gap(0 ≤ 1) = 1 but gap(double 0 ≤ double 1) = 2
not-gap-contraction : ¬ (M.GapContraction chain chain double double-mono)
not-gap-contraction gc with gc {0} {1} (fromℕ≤ {0} {1} z≤n)
... | s≤s ()

------------------------------------------------------------------------
-- (2) The zero valuation: a pseudometric that does not separate points

zero-valuation : V.Valuation
zero-valuation = record { val = λ _ → 0 ; val-mono = λ _ → z≤n ; modular = λ _ _ → refl }

dist-0-1 : V.dist zero-valuation 0 1 ≡ 0
dist-0-1 = refl

0≢1 : ¬ (0 ≡ 1)
0≢1 ()
