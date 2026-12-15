{-# OPTIONS --safe --without-K #-}
-- The chain (ℕ, ≤, max, min) with val = id is a modular valued lattice:
-- max a b + min a b = a + b. The relative size is truncated subtraction,
-- rel a b = max a b ∸ b = a ∸ b, and `rel-triangle` is
-- a ∸ c ≤ (a ∸ b) + (b ∸ c).
module Lattice.ValuedExample where

open import Data.Nat.Base using (ℕ; _+_; _∸_; _⊔_; _⊓_)
open import Data.Nat.Properties using (⊔-⊓-lattice; ⊓-⊔-isLattice; +-identityʳ; +-suc; m⊓n≤n)
open import Algebra.Lattice.Properties.Lattice ⊔-⊓-lattice using (∨-∧-orderTheoreticLattice)
open import Data.Nat.Base using (zero; suc; _≤_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; trans; cong; subst)
import Lattice.Valued
open import Function.Base using (id)

L = ∨-∧-orderTheoreticLattice
open Lattice.Valued L

sym′ : ∀ {x y : ℕ} → x ≡ y → y ≡ x
sym′ refl = refl

max+min : ∀ a b → a ⊔ b + a ⊓ b ≡ a + b
max+min zero b = +-identityʳ b
max+min (suc a) zero = refl
max+min (suc a) (suc b) = trans (cong suc (trans (+-suc (a ⊔ b) (a ⊓ b)) (cong suc (max+min a b)))) (cong suc (sym′ (+-suc a b)))

chain : Valuation
chain = record
  { val = id
  ; val-mono = λ {a} {b} h → subst (_≤ b) (sym′ h) (m⊓n≤n a b)
  ; modular = max+min
  }

-- a ∸ c ≤ (a ∸ b) + (b ∸ c), instantiated from the lattice law.
open Valuation chain
example : 7 ∸ 2 ≡ rel chain 7 2
example = refl
