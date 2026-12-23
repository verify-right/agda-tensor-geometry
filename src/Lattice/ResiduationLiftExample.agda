{-# OPTIONS --safe --without-K #-}
-- On the chain ℕ with α n = 2n and F = b = 3 (enumeration 0..5):
-- b ∧ α F = 3, but transfer F b = 1 and α 1 = 2. The lifting hypothesis fails
-- exactly here (3 is not 2x for x ≤ 3), so image-≤ is strict.
-- With α n = n ∸ 2, F = 5, b = 1 lifting holds (x = 3) and image-≈ gives α 3 = 1.
module Lattice.ResiduationLiftExample where

open import Data.Nat.Base using (ℕ; zero; suc; _∸_; _+_; _*_; _≤_; z≤n; s≤s; _⊓_; _⊔_)
open import Data.Nat.Properties using (⊔-⊓-lattice; _≟_; ∸-monoˡ-≤)
open import Algebra.Lattice.Properties.Lattice ⊔-⊓-lattice using (∨-∧-orderTheoreticLattice)
open import Data.List.Base using (List; _∷_; [])
open import Data.List.Relation.Unary.Any using (Any; here; there)
open import Data.Product.Base using (Σ; _×_; _,_)
open import Relation.Nullary using (Dec)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; cong₂)
import Data.Nat.Properties as NP

L = ∨-∧-orderTheoreticLattice
open import Lattice.Residuation L L
open import Lattice.ResiduationLift L L

to≤ : ∀ {x y} → x ≡ x ⊓ y → x ≤ y
to≤ h = NP.m⊓n≡m⇒m≤n (sym h)

from≤ : ∀ {x y} → x ≤ y → x ≡ x ⊓ y
from≤ h = sym (NP.m≤n⇒m⊓n≡m h)

_≤?ᴸ_ : ∀ x y → Dec (x ≡ x ⊓ y)
x ≤?ᴸ y = x ≟ (x ⊓ y)

elems : List ℕ
elems = 0 ∷ 1 ∷ 2 ∷ 3 ∷ 4 ∷ 5 ∷ []

-- α n = n ∸ 2
α : ℕ → ℕ
α n = n ∸ 2

α-∨ : ∀ x y → α (x ⊔ y) ≡ α (x ⊔ y) ⊓ (α x ⊔ α y)
α-∨ x y = from≤ (NP.≤-reflexive (NP.∸-distribʳ-⊔ 2 x y))

covers5′ : ∀ x → x ≤ 5 → Any (x ≡_) elems
covers5′ 0 _ = here refl
covers5′ 1 _ = there (here refl)
covers5′ 2 _ = there (there (here refl))
covers5′ 3 _ = there (there (there (here refl)))
covers5′ 4 _ = there (there (there (there (here refl))))
covers5′ 5 _ = there (there (there (there (there (here refl)))))
covers5′ (suc (suc (suc (suc (suc (suc n)))))) (s≤s (s≤s (s≤s (s≤s (s≤s ())))))

covers5 : ∀ x → x ≡ x ⊓ 5 → Any (x ≡_) elems
covers5 x h = covers5′ x (to≤ h)

-- lifting at F = 5, b = 1: b ∧ α F = 1 ⊓ 3 = 1 = α 3.
lift51 : Σ ℕ (λ x → x ≡ x ⊓ 5 × α x ≡ 1 ⊓ α 5)
lift51 = 3 , refl , refl

T51 : α (transfer _≤?ᴸ_ _≤?ᴸ_ 0 (λ x → from≤ {0} {x} z≤n) α (λ h → from≤ (∸-monoˡ-≤ 2 (to≤ h))) α-∨ (λ b → from≤ {α 0} {b} z≤n) 5 1 elems) ≡ 1 ⊓ α 5
T51 = image-≈ _≤?ᴸ_ _≤?ᴸ_ 0 (λ x → from≤ {0} {x} z≤n) α (λ h → from≤ (∸-monoˡ-≤ 2 (to≤ h))) α-∨ (λ b → from≤ {α 0} {b} z≤n) elems 5 1 covers5 lift51
