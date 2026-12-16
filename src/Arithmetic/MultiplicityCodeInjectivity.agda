{-# OPTIONS --safe --without-K #-}
-- Example 5.1 of Camps Moreno et al., "Duals of multiplicity codes" (Des. Codes Cryptogr. 94:81 (2026),
-- https://doi.org/10.1007/s10623-026-01812-2), from the general footprint theorem.
-- Nodes {0, 1} ⊂ F₂ in each variable (difference 1, a unit), multiplicity r = 2, so D = r·s = 4 exponents per variable.
-- Rows: pairs of (jet order, node) for the two variables with total jet order < 2, i.e. 12 rows.
--
-- `injective-below-4`: for k ≤ 4, a polynomial of total degree < k whose 12 jets vanish is zero
-- (`Arithmetic.MultiplicityFootprint.footprint-injective` with s = N = 2). Hence the code of degree < k has dimension
-- equal to the number of monomials of total degree < k: 0, 1, 3, 6, 10 (`monomial-count`).
-- This replaces the 94 s Gaussian elimination of `Arithmetic.MultiplicityCodeExample` for k = 4.
module Arithmetic.MultiplicityCodeInjectivity where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _<_; _≤_; _+_)
open import Data.Fin.Base using (Fin; toℕ) renaming (zero to fz; suc to fs)
open import Data.List.Base using (List; []; _∷_; length; filter; cartesianProductWith; applyUpTo)
open import Data.Product.Base using (_,_; _×_; proj₁; proj₂)
open import Data.Bool.Base using (Bool; true; false)
open import Relation.Nullary.Decidable using (does)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
import Data.Nat.Properties as NP
open import Algebra.Bundles using (CommutativeRing)
open import Arithmetic.MultiplicityCodeExample using (F₂)
open import Polynomial.UnitNodeVanishing F₂ using (Sep; sep-cons; sep-nil)
open import Data.List.Relation.Unary.All using (All) renaming (_∷_ to _∷ᴬ_; [] to []ᴬ)
import Arithmetic.MultiplicityFootprint F₂ as MF

nodes : List (Fin 2)
nodes = fs fz ∷ []

sep : Sep (fz ∷ nodes)
sep = sep-cons ((fs fz , refl) ∷ᴬ []ᴬ) (sep-cons []ᴬ sep-nil)

-- Number of monomials x^e y^f with e + f < k (e, f < 4).
monomial-count : ℕ → ℕ
monomial-count k = length (filter (λ p → NP._<?_ (proj₁ p + proj₂ p) k) (cartesianProductWith _,_ (applyUpTo (λ i → i) 4) (applyUpTo (λ i → i) 4)))

counts : monomial-count 0 ≡ 0 × monomial-count 1 ≡ 1 × monomial-count 2 ≡ 3 × monomial-count 3 ≡ 6 × monomial-count 4 ≡ 10
counts = refl , refl , refl , refl , refl

open CommutativeRing F₂ using (Carrier; _≈_; _*_; 0#)
open import Polynomial.BoundedSum F₂ using (sumN)
open import Polynomial.ListRing F₂ using (X)
open import Polynomial.ListTaylor F₂ using (pow)

-- The 12 jet conditions: for rows ρ₁, ρ₂ (a node and a jet order below 2 in each variable) of total order < 2,
-- Σ v e₁ e₂ · D^{i₁} X^{e₁}(a₁) · D^{i₂} X^{e₂}(a₂) = 0, with D the Hasse derivative (Taylor coefficient).
injective-below-4 : ∀ k → k ≤ 4 → ∀ (v : ℕ → ℕ → Carrier) →
  (∀ e₁ e₂ → k ≤ e₁ + e₂ → v e₁ e₂ ≡ 0#) →
  (∀ ρ₁ ρ₂ → MF.level fz nodes sep 2 ρ₁ + MF.level fz nodes sep 2 ρ₂ < 2 →
     sumN 4 (λ e₁ → sumN 4 (λ e₂ → (MF.jet fz nodes sep 2 ρ₁ (pow X e₁) * MF.jet fz nodes sep 2 ρ₂ (pow X e₂)) * v e₁ e₂)) ≡ 0#) →
  ∀ e₁ e₂ → e₁ < 4 → e₂ < 4 → v e₁ e₂ ≡ 0#
injective-below-4 k k≤4 v vz hyp = MF.footprint-injective fz nodes sep 2 k 2 v k≤4 vz hyp
