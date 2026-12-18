{-# OPTIONS --safe --without-K #-}
-- Equality certificates for the steps of a complete flag.
--
-- `FlagEquations.flag-equations` shows that the stacked rows cut out F_i = ker H_i. Hence the two presentations have an
-- equality certificate and the same reduced echelon form (`LinearAlgebra.PresentationEquality`): the equations of a flag
-- step can be chosen one per step without changing its canonical presentation.
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Nat.Base using (ℕ; suc; _+_; _≤_; _<_)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (∃; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
module Lattice.FlagCertificates {q : ℕ}
  {_⊕_ _⊗_ : Fin q → Fin q → Fin q} {⊖_ : Fin q → Fin q} {𝟘 𝟙 : Fin q}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (nontrivial : 𝟙 ≢ 𝟘) where

open import Data.Fin.Properties using (_≟_)
open import LinearAlgebra.Elimination isField _≟_ inverse using (Matrix; Kernel; module Solve)
open import LinearAlgebra.PresentationEquality isField nontrivial _≟_ inverse using (Equal; complete; same-form)
open import LinearAlgebra.ReducedEchelon.Existence isField nontrivial _≟_ inverse using (form)
open import Lattice.FlagTableRealization isField inverse nontrivial using (eqs)
open import Lattice.FlagEquations isField inverse nontrivial using (α; flag-equations)

module _ {n} (p : ℕ → ℕ) (H : ∀ i → Matrix (p i) n)
         (nest : ∀ i → i < n → ∀ x → Kernel (H (suc i)) x → Kernel (H i) x)
         (dim : ∀ i → i ≤ n → Solve.nullity (H i) + i ≡ n) (i : ℕ) (i≤n : i ≤ n) where

  private
    rows = eqs (α p H nest dim) i
    both = flag-equations p H nest dim i i≤n

  step-certificate : Equal rows (H i)
  step-certificate = complete rows (H i) (proj₁ both) (proj₂ both)

  step-form : form rows ≡ form (H i)
  step-form = same-form rows (H i) step-certificate
