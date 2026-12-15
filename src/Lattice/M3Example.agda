{-# OPTIONS --safe --without-K #-}
-- The lattice M₃ of subspaces of F₂²: 0, the three lines A, B, C and the plane T,
-- with val = dimension. It is the smallest non-distributive modular lattice.
-- Regression for `Lattice.Submodular`: for a = C, x = A, y = B the exact defect
-- val (a ∧ (x ∨ y)) − val ((a ∧ x) ∨ (a ∧ y)) = 1 − 0 = 1, and the symmetric
-- distance dist C (·) has submodularity slack 2 (one from each of the meet and join sides).
-- The lattice is given by its operation tables; the subspace lattice of a general space
-- is a separate construction.
module Lattice.M3Example where

open import Data.Nat.Base using (ℕ; _+_; _∸_; z≤n; s≤s) renaming (_≤_ to _≤ₙ_)
open import Data.Nat.Properties using (≤-refl)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong₂)
open import Algebra.Lattice.Bundles using (Lattice)
open import Algebra.Lattice.Structures using (IsLattice)
open import Data.Product.Base using (_,_)

data M3 : Set where O A B C T : M3

infixr 6 _∨_
infixr 7 _∧_

_∨_ : M3 → M3 → M3
_∨_ O O = O
_∨_ O A = A
_∨_ O B = B
_∨_ O C = C
_∨_ O T = T
_∨_ A O = A
_∨_ A A = A
_∨_ A B = T
_∨_ A C = T
_∨_ A T = T
_∨_ B O = B
_∨_ B A = T
_∨_ B B = B
_∨_ B C = T
_∨_ B T = T
_∨_ C O = C
_∨_ C A = T
_∨_ C B = T
_∨_ C C = C
_∨_ C T = T
_∨_ T O = T
_∨_ T A = T
_∨_ T B = T
_∨_ T C = T
_∨_ T T = T

_∧_ : M3 → M3 → M3
_∧_ O O = O
_∧_ O A = O
_∧_ O B = O
_∧_ O C = O
_∧_ O T = O
_∧_ A O = O
_∧_ A A = A
_∧_ A B = O
_∧_ A C = O
_∧_ A T = A
_∧_ B O = O
_∧_ B A = O
_∧_ B B = B
_∧_ B C = O
_∧_ B T = B
_∧_ C O = O
_∧_ C A = O
_∧_ C B = O
_∧_ C C = C
_∧_ C T = C
_∧_ T O = O
_∧_ T A = A
_∧_ T B = B
_∧_ T C = C
_∧_ T T = T

∨-comm : ∀ x y → x ∨ y ≡ y ∨ x
∨-comm O O = refl
∨-comm O A = refl
∨-comm O B = refl
∨-comm O C = refl
∨-comm O T = refl
∨-comm A O = refl
∨-comm A A = refl
∨-comm A B = refl
∨-comm A C = refl
∨-comm A T = refl
∨-comm B O = refl
∨-comm B A = refl
∨-comm B B = refl
∨-comm B C = refl
∨-comm B T = refl
∨-comm C O = refl
∨-comm C A = refl
∨-comm C B = refl
∨-comm C C = refl
∨-comm C T = refl
∨-comm T O = refl
∨-comm T A = refl
∨-comm T B = refl
∨-comm T C = refl
∨-comm T T = refl
∧-comm : ∀ x y → x ∧ y ≡ y ∧ x
∧-comm O O = refl
∧-comm O A = refl
∧-comm O B = refl
∧-comm O C = refl
∧-comm O T = refl
∧-comm A O = refl
∧-comm A A = refl
∧-comm A B = refl
∧-comm A C = refl
∧-comm A T = refl
∧-comm B O = refl
∧-comm B A = refl
∧-comm B B = refl
∧-comm B C = refl
∧-comm B T = refl
∧-comm C O = refl
∧-comm C A = refl
∧-comm C B = refl
∧-comm C C = refl
∧-comm C T = refl
∧-comm T O = refl
∧-comm T A = refl
∧-comm T B = refl
∧-comm T C = refl
∧-comm T T = refl
∨-assoc : ∀ x y z → (x ∨ y) ∨ z ≡ x ∨ (y ∨ z)
∨-assoc O O O = refl
∨-assoc O O A = refl
∨-assoc O O B = refl
∨-assoc O O C = refl
∨-assoc O O T = refl
∨-assoc O A O = refl
∨-assoc O A A = refl
∨-assoc O A B = refl
∨-assoc O A C = refl
∨-assoc O A T = refl
∨-assoc O B O = refl
∨-assoc O B A = refl
∨-assoc O B B = refl
∨-assoc O B C = refl
∨-assoc O B T = refl
∨-assoc O C O = refl
∨-assoc O C A = refl
∨-assoc O C B = refl
∨-assoc O C C = refl
∨-assoc O C T = refl
∨-assoc O T O = refl
∨-assoc O T A = refl
∨-assoc O T B = refl
∨-assoc O T C = refl
∨-assoc O T T = refl
∨-assoc A O O = refl
∨-assoc A O A = refl
∨-assoc A O B = refl
∨-assoc A O C = refl
∨-assoc A O T = refl
∨-assoc A A O = refl
∨-assoc A A A = refl
∨-assoc A A B = refl
∨-assoc A A C = refl
∨-assoc A A T = refl
∨-assoc A B O = refl
∨-assoc A B A = refl
∨-assoc A B B = refl
∨-assoc A B C = refl
∨-assoc A B T = refl
∨-assoc A C O = refl
∨-assoc A C A = refl
∨-assoc A C B = refl
∨-assoc A C C = refl
∨-assoc A C T = refl
∨-assoc A T O = refl
∨-assoc A T A = refl
∨-assoc A T B = refl
∨-assoc A T C = refl
∨-assoc A T T = refl
∨-assoc B O O = refl
∨-assoc B O A = refl
∨-assoc B O B = refl
∨-assoc B O C = refl
∨-assoc B O T = refl
∨-assoc B A O = refl
∨-assoc B A A = refl
∨-assoc B A B = refl
∨-assoc B A C = refl
∨-assoc B A T = refl
∨-assoc B B O = refl
∨-assoc B B A = refl
∨-assoc B B B = refl
∨-assoc B B C = refl
∨-assoc B B T = refl
∨-assoc B C O = refl
∨-assoc B C A = refl
∨-assoc B C B = refl
∨-assoc B C C = refl
∨-assoc B C T = refl
∨-assoc B T O = refl
∨-assoc B T A = refl
∨-assoc B T B = refl
∨-assoc B T C = refl
∨-assoc B T T = refl
∨-assoc C O O = refl
∨-assoc C O A = refl
∨-assoc C O B = refl
∨-assoc C O C = refl
∨-assoc C O T = refl
∨-assoc C A O = refl
∨-assoc C A A = refl
∨-assoc C A B = refl
∨-assoc C A C = refl
∨-assoc C A T = refl
∨-assoc C B O = refl
∨-assoc C B A = refl
∨-assoc C B B = refl
∨-assoc C B C = refl
∨-assoc C B T = refl
∨-assoc C C O = refl
∨-assoc C C A = refl
∨-assoc C C B = refl
∨-assoc C C C = refl
∨-assoc C C T = refl
∨-assoc C T O = refl
∨-assoc C T A = refl
∨-assoc C T B = refl
∨-assoc C T C = refl
∨-assoc C T T = refl
∨-assoc T O O = refl
∨-assoc T O A = refl
∨-assoc T O B = refl
∨-assoc T O C = refl
∨-assoc T O T = refl
∨-assoc T A O = refl
∨-assoc T A A = refl
∨-assoc T A B = refl
∨-assoc T A C = refl
∨-assoc T A T = refl
∨-assoc T B O = refl
∨-assoc T B A = refl
∨-assoc T B B = refl
∨-assoc T B C = refl
∨-assoc T B T = refl
∨-assoc T C O = refl
∨-assoc T C A = refl
∨-assoc T C B = refl
∨-assoc T C C = refl
∨-assoc T C T = refl
∨-assoc T T O = refl
∨-assoc T T A = refl
∨-assoc T T B = refl
∨-assoc T T C = refl
∨-assoc T T T = refl
∧-assoc : ∀ x y z → (x ∧ y) ∧ z ≡ x ∧ (y ∧ z)
∧-assoc O O O = refl
∧-assoc O O A = refl
∧-assoc O O B = refl
∧-assoc O O C = refl
∧-assoc O O T = refl
∧-assoc O A O = refl
∧-assoc O A A = refl
∧-assoc O A B = refl
∧-assoc O A C = refl
∧-assoc O A T = refl
∧-assoc O B O = refl
∧-assoc O B A = refl
∧-assoc O B B = refl
∧-assoc O B C = refl
∧-assoc O B T = refl
∧-assoc O C O = refl
∧-assoc O C A = refl
∧-assoc O C B = refl
∧-assoc O C C = refl
∧-assoc O C T = refl
∧-assoc O T O = refl
∧-assoc O T A = refl
∧-assoc O T B = refl
∧-assoc O T C = refl
∧-assoc O T T = refl
∧-assoc A O O = refl
∧-assoc A O A = refl
∧-assoc A O B = refl
∧-assoc A O C = refl
∧-assoc A O T = refl
∧-assoc A A O = refl
∧-assoc A A A = refl
∧-assoc A A B = refl
∧-assoc A A C = refl
∧-assoc A A T = refl
∧-assoc A B O = refl
∧-assoc A B A = refl
∧-assoc A B B = refl
∧-assoc A B C = refl
∧-assoc A B T = refl
∧-assoc A C O = refl
∧-assoc A C A = refl
∧-assoc A C B = refl
∧-assoc A C C = refl
∧-assoc A C T = refl
∧-assoc A T O = refl
∧-assoc A T A = refl
∧-assoc A T B = refl
∧-assoc A T C = refl
∧-assoc A T T = refl
∧-assoc B O O = refl
∧-assoc B O A = refl
∧-assoc B O B = refl
∧-assoc B O C = refl
∧-assoc B O T = refl
∧-assoc B A O = refl
∧-assoc B A A = refl
∧-assoc B A B = refl
∧-assoc B A C = refl
∧-assoc B A T = refl
∧-assoc B B O = refl
∧-assoc B B A = refl
∧-assoc B B B = refl
∧-assoc B B C = refl
∧-assoc B B T = refl
∧-assoc B C O = refl
∧-assoc B C A = refl
∧-assoc B C B = refl
∧-assoc B C C = refl
∧-assoc B C T = refl
∧-assoc B T O = refl
∧-assoc B T A = refl
∧-assoc B T B = refl
∧-assoc B T C = refl
∧-assoc B T T = refl
∧-assoc C O O = refl
∧-assoc C O A = refl
∧-assoc C O B = refl
∧-assoc C O C = refl
∧-assoc C O T = refl
∧-assoc C A O = refl
∧-assoc C A A = refl
∧-assoc C A B = refl
∧-assoc C A C = refl
∧-assoc C A T = refl
∧-assoc C B O = refl
∧-assoc C B A = refl
∧-assoc C B B = refl
∧-assoc C B C = refl
∧-assoc C B T = refl
∧-assoc C C O = refl
∧-assoc C C A = refl
∧-assoc C C B = refl
∧-assoc C C C = refl
∧-assoc C C T = refl
∧-assoc C T O = refl
∧-assoc C T A = refl
∧-assoc C T B = refl
∧-assoc C T C = refl
∧-assoc C T T = refl
∧-assoc T O O = refl
∧-assoc T O A = refl
∧-assoc T O B = refl
∧-assoc T O C = refl
∧-assoc T O T = refl
∧-assoc T A O = refl
∧-assoc T A A = refl
∧-assoc T A B = refl
∧-assoc T A C = refl
∧-assoc T A T = refl
∧-assoc T B O = refl
∧-assoc T B A = refl
∧-assoc T B B = refl
∧-assoc T B C = refl
∧-assoc T B T = refl
∧-assoc T C O = refl
∧-assoc T C A = refl
∧-assoc T C B = refl
∧-assoc T C C = refl
∧-assoc T C T = refl
∧-assoc T T O = refl
∧-assoc T T A = refl
∧-assoc T T B = refl
∧-assoc T T C = refl
∧-assoc T T T = refl
∨-absorbs-∧ : ∀ x y → x ∨ (x ∧ y) ≡ x
∨-absorbs-∧ O O = refl
∨-absorbs-∧ O A = refl
∨-absorbs-∧ O B = refl
∨-absorbs-∧ O C = refl
∨-absorbs-∧ O T = refl
∨-absorbs-∧ A O = refl
∨-absorbs-∧ A A = refl
∨-absorbs-∧ A B = refl
∨-absorbs-∧ A C = refl
∨-absorbs-∧ A T = refl
∨-absorbs-∧ B O = refl
∨-absorbs-∧ B A = refl
∨-absorbs-∧ B B = refl
∨-absorbs-∧ B C = refl
∨-absorbs-∧ B T = refl
∨-absorbs-∧ C O = refl
∨-absorbs-∧ C A = refl
∨-absorbs-∧ C B = refl
∨-absorbs-∧ C C = refl
∨-absorbs-∧ C T = refl
∨-absorbs-∧ T O = refl
∨-absorbs-∧ T A = refl
∨-absorbs-∧ T B = refl
∨-absorbs-∧ T C = refl
∨-absorbs-∧ T T = refl
∧-absorbs-∨ : ∀ x y → x ∧ (x ∨ y) ≡ x
∧-absorbs-∨ O O = refl
∧-absorbs-∨ O A = refl
∧-absorbs-∨ O B = refl
∧-absorbs-∨ O C = refl
∧-absorbs-∨ O T = refl
∧-absorbs-∨ A O = refl
∧-absorbs-∨ A A = refl
∧-absorbs-∨ A B = refl
∧-absorbs-∨ A C = refl
∧-absorbs-∨ A T = refl
∧-absorbs-∨ B O = refl
∧-absorbs-∨ B A = refl
∧-absorbs-∨ B B = refl
∧-absorbs-∨ B C = refl
∧-absorbs-∨ B T = refl
∧-absorbs-∨ C O = refl
∧-absorbs-∨ C A = refl
∧-absorbs-∨ C B = refl
∧-absorbs-∨ C C = refl
∧-absorbs-∨ C T = refl
∧-absorbs-∨ T O = refl
∧-absorbs-∨ T A = refl
∧-absorbs-∨ T B = refl
∧-absorbs-∨ T C = refl
∧-absorbs-∨ T T = refl

isLattice : IsLattice _≡_ _∨_ _∧_
isLattice = record
  { isEquivalence = record { refl = refl ; sym = λ { refl → refl } ; trans = λ { refl q → q } }
  ; ∨-comm = ∨-comm ; ∨-assoc = ∨-assoc ; ∨-cong = cong₂ _∨_
  ; ∧-comm = ∧-comm ; ∧-assoc = ∧-assoc ; ∧-cong = cong₂ _∧_
  ; absorptive = ∨-absorbs-∧ , ∧-absorbs-∨
  }

algLattice : Lattice _ _
algLattice = record { isLattice = isLattice }

open import Algebra.Lattice.Properties.Lattice algLattice using (∨-∧-orderTheoreticLattice)
L = ∨-∧-orderTheoreticLattice
open import Lattice.Valued L

dim : M3 → ℕ
dim O = 0
dim A = 1
dim B = 1
dim C = 1
dim T = 2

dim-mono : ∀ {a b} → a ≡ a ∧ b → dim a ≤ₙ dim b
dim-mono {O} {O} _ = z≤n
dim-mono {O} {A} _ = z≤n
dim-mono {O} {B} _ = z≤n
dim-mono {O} {C} _ = z≤n
dim-mono {O} {T} _ = z≤n
dim-mono {A} {O} ()
dim-mono {A} {A} _ = ≤-refl
dim-mono {A} {B} ()
dim-mono {A} {C} ()
dim-mono {A} {T} _ = s≤s z≤n
dim-mono {B} {O} ()
dim-mono {B} {A} ()
dim-mono {B} {B} _ = ≤-refl
dim-mono {B} {C} ()
dim-mono {B} {T} _ = s≤s z≤n
dim-mono {C} {O} ()
dim-mono {C} {A} ()
dim-mono {C} {B} ()
dim-mono {C} {C} _ = ≤-refl
dim-mono {C} {T} _ = s≤s z≤n
dim-mono {T} {O} ()
dim-mono {T} {A} ()
dim-mono {T} {B} ()
dim-mono {T} {C} ()
dim-mono {T} {T} _ = ≤-refl

dim-modular : ∀ a b → dim (a ∨ b) + dim (a ∧ b) ≡ dim a + dim b
dim-modular O O = refl
dim-modular O A = refl
dim-modular O B = refl
dim-modular O C = refl
dim-modular O T = refl
dim-modular A O = refl
dim-modular A A = refl
dim-modular A B = refl
dim-modular A C = refl
dim-modular A T = refl
dim-modular B O = refl
dim-modular B A = refl
dim-modular B B = refl
dim-modular B C = refl
dim-modular B T = refl
dim-modular C O = refl
dim-modular C A = refl
dim-modular C B = refl
dim-modular C C = refl
dim-modular C T = refl
dim-modular T O = refl
dim-modular T A = refl
dim-modular T B = refl
dim-modular T C = refl
dim-modular T T = refl

dimension : Valuation
dimension = record { val = dim ; val-mono = dim-mono ; modular = dim-modular }

open import Lattice.Submodular L

-- Exact defect for a = C, x = A, y = B.
defect-C-A-B : defect dimension C A B ≡ 1
defect-C-A-B = refl

-- Symmetric distance from C: slack 2 in submodularity.
dist-slack : dist dimension C (A ∧ B) + dist dimension C (A ∨ B) + 2 ≡ dist dimension C A + dist dimension C B
dist-slack = refl
