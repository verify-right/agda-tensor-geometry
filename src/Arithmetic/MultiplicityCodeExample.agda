{-# OPTIONS --safe --without-K #-}
-- Example 5.1 of Camps Moreno, Fidalgo-Díaz, López, Martínez-Peñas, Ruano, San-José, "Duals of multiplicity codes",
-- Des. Codes Cryptogr. 94:81 (2026), https://doi.org/10.1007/s10623-026-01812-2:
-- over F₂, two variables, multiplicity r = 2 at all four points of F₂², the code of polynomials of degree < k observed
-- through the Hasse derivatives D^i f(a), |i| < 2 (length 3·4 = 12) has dimension 0, 1, 3, 6, 10, 12 for k = 0, …, 5.
-- The dimension is the rank of the matrix (a,i) × (e,f) ↦ C(e,i₁) C(f,i₂) a₁^(e−i₁) a₂^(f−i₂) mod 2, the Hasse jets of the monomial
-- x^e y^f; the rank is computed by `LinearAlgebra.Elimination`. Checked here for k ≤ 3 (dimensions 0, 1, 3, 6); k = 4 (10)
-- also checks (94 s, excluded to keep the module fast) and k = 4, 5 (10, 12) are confirmed by `scripts/multiplicity_dims.py`.
-- This is a computation of the dimension counts only, not a proof of the general rank formula.
module Arithmetic.MultiplicityCodeExample where

open import Level using (0ℓ)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _+_; _*_; _^_; _∸_)
open import Data.Nat.DivMod using (_/_)
open import Data.Nat.DivMod using (_%_; _mod_)
open import Data.Nat.Combinatorics using (_C_)
open import Data.Fin.Base using (Fin) renaming (zero to fz; suc to fs)
open import Data.Fin.Base using (toℕ)
open import Data.Product.Base using (_,_; ∃; _×_)
open import Data.Empty using (⊥-elim)
open import Data.List.Base using (List; []; _∷_; lookup; length)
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

open import Data.Fin.Properties using (_≟_)
open import LinearAlgebra.Elimination isCommutativeRing _≟_ inverse using (Matrix; module Solve)

-- Monomials x^e y^f in order of total degree.
monomials : List (ℕ × ℕ)
monomials = (0 , 0) ∷ (1 , 0) ∷ (0 , 1) ∷ (2 , 0) ∷ (1 , 1) ∷ (0 , 2) ∷ (3 , 0) ∷ (2 , 1) ∷ (1 , 2) ∷ (0 , 3)
  ∷ (4 , 0) ∷ (3 , 1) ∷ (2 , 2) ∷ (1 , 3) ∷ (0 , 4) ∷ []

-- The 15 monomials of degree < 5; the first k(k+1)/2 are those of degree < k.
col : ℕ → ℕ × ℕ
col c = go monomials c
  where
  go : List (ℕ × ℕ) → ℕ → ℕ × ℕ
  go [] _ = 0 , 0
  go (m ∷ ms) zero = m
  go (m ∷ ms) (suc c) = go ms c

-- Rows: node a = (a₁,a₂) = (r/6 % 2, r/3 % 2) and jet i ∈ {(0,0),(1,0),(0,1)} = r % 3.
jet : ℕ → ℕ × ℕ
jet 0 = 0 , 0
jet 1 = 1 , 0
jet _ = 0 , 1

hasse : ℕ × ℕ → ℕ × ℕ → ℕ × ℕ → ℕ
hasse (e , f) (i₁ , i₂) (a₁ , a₂) = (e C i₁) * (f C i₂) * (a₁ ^ (e ∸ i₁)) * (a₂ ^ (f ∸ i₂))

jets : ∀ T → Matrix 12 T
jets T r c = (hasse (col (toℕ c)) (jet (toℕ r % 3)) (((toℕ r / 6) % 2) , ((toℕ r / 3) % 2))) mod 2

-- Dimensions of the code of degree < k: k(k+1)/2 monomials.
dim₀ dim₁ dim₂ dim₃ : ℕ
dim₀ = Solve.rank (jets 0)
dim₁ = Solve.rank (jets 1)
dim₂ = Solve.rank (jets 3)
dim₃ = Solve.rank (jets 6)

dims-check : dim₀ ≡ 0 × dim₁ ≡ 1 × dim₂ ≡ 3 × dim₃ ≡ 6
dims-check = refl , refl , refl , refl
