{-# OPTIONS --safe --without-K #-}
-- The subspace lattice of F₂² as kernel-presented subspaces, and its Harder–Narasimhan series.
module Presentation.F2Example where

open import Level using (0ℓ)
open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Fin.Base using (Fin) renaming (zero to fz; suc to fs)
open import Data.Product.Base using (_,_; ∃; _×_)
open import Data.Empty using (⊥-elim)
open import Algebra.Bundles using (CommutativeRing)
open import Relation.Nullary.Decidable using (from-yes)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl)
open import Ring.FiniteTable using (modular; laws?; ring)

F₂ : CommutativeRing 0ℓ 0ℓ
F₂ = ring (modular 1) (from-yes (laws? (modular 1)))

open CommutativeRing F₂ using (isCommutativeRing) renaming (_*_ to _⊗_; 1# to 𝟙; 0# to 𝟘)

inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙
inverse fz ¬z = ⊥-elim (¬z refl)
inverse (fs fz) _ = fs fz , refl

nontrivial : 𝟙 ≢ 𝟘
nontrivial ()

open import Presentation.Subspace isCommutativeRing inverse nontrivial 2

-- Constraint matrices.
Top : Sub
Top = 0 , λ ()

Bot : Sub
Bot = 2 , λ { fz fz → fs fz ; fz (fs fz) → fz ; (fs fz) fz → fz ; (fs fz) (fs fz) → fs fz }

-- the lines spanned by (1,0), (0,1), (1,1)
LA LB LC : Sub
LA = 1 , λ { fz fz → fz ; fz (fs fz) → fs fz }
LB = 1 , λ { fz fz → fs fz ; fz (fs fz) → fz }
LC = 1 , λ { fz fz → fs fz ; fz (fs fz) → fs fz }

dims : dim Top ≡ 2 × dim Bot ≡ 0 × dim LA ≡ 1
dims = refl , refl , refl
