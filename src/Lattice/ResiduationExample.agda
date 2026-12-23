{-# OPTIONS --safe --without-K #-}
-- Residuation on the chain ℕ along α n = n ∸ 2, enumerated on 0..5.
-- transfer 5 1 = max { x ≤ 5 | x ∸ 2 ≤ 1 } = 3.
module Lattice.ResiduationExample where

open import Data.Nat.Base using (ℕ; zero; suc; _∸_; _≤_; z≤n; _⊓_; _⊔_)
open import Data.Nat.Properties using (⊔-⊓-lattice; _≟_; ∸-monoˡ-≤)
open import Algebra.Lattice.Properties.Lattice ⊔-⊓-lattice using (∨-∧-orderTheoreticLattice)
open import Data.List.Base using (List; _∷_; [])
open import Relation.Nullary using (Dec)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym)
import Data.Nat.Properties as NP

L = ∨-∧-orderTheoreticLattice
open import Lattice.Residuation L L

-- The order-theoretic ≤ of the lattice is x ≡ x ⊓ y.
to≤ : ∀ {x y} → x ≡ x ⊓ y → x ≤ y
to≤ h = NP.m⊓n≡m⇒m≤n (sym h)

from≤ : ∀ {x y} → x ≤ y → x ≡ x ⊓ y
from≤ h = sym (NP.m≤n⇒m⊓n≡m h)

_≤?ᴸ_ : ∀ x y → Dec (x ≡ x ⊓ y)
x ≤?ᴸ y = x ≟ (x ⊓ y)

α : ℕ → ℕ
α n = n ∸ 2

elems : List ℕ
elems = 0 ∷ 1 ∷ 2 ∷ 3 ∷ 4 ∷ 5 ∷ []

α-∨ : ∀ x y → α (x ⊔ y) ≡ α (x ⊔ y) ⊓ (α x ⊔ α y)
α-∨ x y = from≤ (NP.≤-reflexive (NP.∸-distribʳ-⊔ 2 x y))

-- transfer 5 1 = max { x ≤ 5 | x ∸ 2 ≤ 1 } = 3
T : ℕ
T = transfer _≤?ᴸ_ _≤?ᴸ_ 0 (λ x → from≤ {0} {x} z≤n) α (λ h → from≤ (∸-monoˡ-≤ 2 (to≤ h))) α-∨ (λ b → from≤ {α 0} {b} z≤n) 5 1 elems

_ : T ≡ 3
_ = refl
