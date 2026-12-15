{-# OPTIONS --safe --without-K #-}
-- Subgroup flattening rank for a non-elementary abelian group.
--
-- A = B = ℤ/4ℤ, C = ⟨(1,2)⟩ = {(0,0), (1,2), (2,0), (3,2)} = {(x,y) | y = 2x}, field F₂.
-- K_A = {0,2}, K_B = {0}, X = ℤ/4ℤ, Y = {0,2}: n·|C| = |X||Y| gives n = 8/4 = 2.
-- The indicator matrix has flattening rank 2 over F₂ (and over every field).
module Group.SubgroupRankExample where

open import Level using (0ℓ)
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin) renaming (zero to fz; suc to fs)
open import Data.Product.Base using (_,_; ∃)
open import Data.Empty using (⊥-elim)
open import Data.Bool.Base using (Bool; true)
open import Data.Fin.Properties using (_≟_; all?)
open import Data.Bool.Properties using () renaming (_≟_ to _≟ᵇ_)
open import Relation.Nullary.Decidable using (from-yes; _→-dec_)
open import Relation.Nullary using (does)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl)
open import Algebra.Bundles using (CommutativeRing)
open import Ring.FiniteTable using (modular; laws?; ring)

F₂ : CommutativeRing 0ℓ 0ℓ
F₂ = ring (modular 1) (from-yes (laws? (modular 1)))

Z4 : CommutativeRing 0ℓ 0ℓ
Z4 = ring (modular 3) (from-yes (laws? (modular 3)))

open CommutativeRing F₂ using () renaming (isCommutativeRing to isF₂; _*_ to _⊗_; 1# to 𝟙; 0# to 𝟘)
open CommutativeRing Z4 using (_+_; -_; 0#; +-isAbelianGroup)

inverse₂ : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙
inverse₂ fz ¬z = ⊥-elim (¬z refl)
inverse₂ (fs fz) _ = fs fz , refl

nontrivial₂ : 𝟙 ≢ 𝟘
nontrivial₂ ()

-- C = {(x, y) | y = 2x}
C : Fin 4 → Fin 4 → Bool
C x y = does (y ≟ (x + x))

C0 : C 0# 0# ≡ true
C0 = refl

Csub-all : ∀ x y x′ y′ → C x y ≡ true → C x′ y′ ≡ true → C (x + (- x′)) (y + (- y′)) ≡ true
Csub-all = from-yes (all? λ x → all? λ y → all? λ x′ → all? λ y′ →
  (C x y ≟ᵇ true) →-dec ((C x′ y′ ≟ᵇ true) →-dec (C (x + (- x′)) (y + (- y′)) ≟ᵇ true)))

Csub : ∀ {x y x′ y′} → C x y ≡ true → C x′ y′ ≡ true → C (x + (- x′)) (y + (- y′)) ≡ true
Csub {x} {y} {x′} {y′} = Csub-all x y x′ y′

import Group.SubgroupRank as SR
open SR isF₂ inverse₂ nontrivial₂ {4} {4} _+_ -_ 0# +-isAbelianGroup _+_ -_ 0# +-isAbelianGroup C C0 (λ {x} {y} {x′} {y′} → Csub {x} {y} {x′} {y′})

-- The number of classes is 2, |C| = 4, |X| = 4, |Y| = 2: 2·4 = 4·2.
classes-2 : n ≡ 2
classes-2 = refl

card-values : card-C ≡ 4
card-values = refl

X-4 : card-X ≡ 4
X-4 = refl

Y-2 : card-Y ≡ 2
Y-2 = refl
