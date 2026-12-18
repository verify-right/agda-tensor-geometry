{-# OPTIONS --safe --without-K #-}
-- Degreewise Künneth dimension formula for the product coefficient complex.
--
-- The contraction of `GradedKunnethBridge` is graded (`FieldKunneth.graded`) for the product of the reduced gradings δN₁, δN₂
-- of the A-side and B-side coefficient complexes. The number of homology classes of degree d is therefore
--   count (δN₁ ⊗ δN₂) d = Σ_i count δN₂ (d − δN₁ i)     (`Algebra.DegreeCount.count-⊗`),
-- with i running over the m₁ homology classes of the A-side.
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
module Presentation.GradedKunnethDegrees {q : ℕ}
  {_⊕_ _⊗_ : Fin q → Fin q → Fin q} {⊖_ : Fin q → Fin q} {𝟘 𝟙 : Fin q}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (nontrivial : 𝟙 ≢ 𝟘)
  {m m′ r s n p : ℕ} (Rs : Fin m → Fin r → Fin n → Fin q) (Ss : Fin m′ → Fin s → Fin p → Fin q) where

open import Data.Fin.Properties using (_≟_)
open import Data.Integer.Base using (ℤ; _-_)
open import LinearAlgebra.Elimination isField _≟_ inverse using (Field)
open import Presentation.FlatCoefficients isField inverse nontrivial Rs Ss
open import Presentation.FlatKunnethData isField inverse nontrivial Rs Ss
open import Presentation.FlatDifferential isField inverse nontrivial Rs Ss using (dA)
open import Algebra.MatrixContraction Field using (act)
open import Algebra.RecursiveCancellation Field (λ x → x ≟ 𝟘) inverse using (GradedReduced)
import Algebra.FieldKunneth Field (λ x → x ≟ 𝟘) inverse a b as FK
open import Algebra.DegreeCount using (count; count-⊗; sumFin)
import Algebra.DegreeCount as DC
import Algebra.ProductGrading Field as PG

-- Reduced gradings (degrees of the homology classes) of the two factors.
δN₁ = GradedReduced.δN (FK.r₁ (act dA) δA linA hA ddA (act dB) δB linB hB ddB)
δN₂ = GradedReduced.δN (FK.r₂ (act dA) δA linA hA ddA (act dB) δB linB hB ddB)

m₁ m₂ : ℕ
m₁ = GradedReduced.m (FK.r₁ (act dA) δA linA hA ddA (act dB) δB linB hB ddB)
m₂ = GradedReduced.m (FK.r₂ (act dA) δA linA hA ddA (act dB) δB linB hB ddB)

-- The product contraction is graded for the product of the reduced gradings.
product-graded = FK.graded (act dA) δA linA hA ddA (act dB) δB linB hB ddB

-- Degreewise Künneth dimension formula.
degree-formula : ∀ d → count (δN₁ DC.⊗ δN₂) d ≡ sumFin m₁ (λ i → count δN₂ (d - δN₁ i))
degree-formula d = count-⊗ δN₁ δN₂ d
