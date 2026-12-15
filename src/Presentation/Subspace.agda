{-# OPTIONS --safe --without-K #-}
-- The lattice of subspaces of Fⁿ presented by kernels of matrices.
--
-- A subspace is a constraint matrix R (any number of rows); it denotes ker R. The order is
-- semantic inclusion, equality is mutual inclusion. Meet stacks constraints; join is the
-- annihilator of the concatenated kernel generators (`Presentation.Join`). Dimension is
-- the nullity and satisfies the modular law (`Presentation.JoinDimension`).
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
module Presentation.Subspace {q : ℕ}
  {_⊕_ _⊗_ : Fin q → Fin q → Fin q} {⊖_ : Fin q → Fin q} {𝟘 𝟙 : Fin q}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → _⊗_ x y ≡ 𝟙)
  (nontrivial : 𝟙 ≢ 𝟘) (n : ℕ) where

open import Data.Nat.Base as ℕ using ()
open import Data.Fin.Properties using (_≟_)
open import Data.Product.Base using (Σ; _,_; _×_; proj₁; proj₂)
open import Relation.Binary.Bundles using (Poset)
open import Relation.Binary.Structures using (IsEquivalence; IsPartialOrder; IsPreorder)
open import Relation.Binary.Lattice.Bundles using (Lattice)
open import Relation.Binary.Lattice.Structures using (IsLattice)
open import Relation.Binary.Lattice.Definitions using (Supremum; Infimum)
open import Level using (0ℓ)
open import LinearAlgebra.Elimination isField _≟_ inverse using (Matrix; Row; module Solve; Kernel)
open import LinearAlgebra.TensorKernelNullity isField inverse nontrivial using (stack; stack-kernel; stack-top; stack-bottom)
open import Presentation.Join isField inverse nontrivial using (joinC; join-upperˡ; join-upperʳ; join-least)
open import LinearAlgebra.RankMono isField inverse nontrivial using (nullity-mono)
open import Presentation.JoinDimension isField inverse nontrivial using (modular-nullity)

Sub : Set
Sub = Σ ℕ (λ m → Matrix m n)

_≤_ : Sub → Sub → Set
(_ , R) ≤ (_ , S) = ∀ v → Kernel R v → Kernel S v

_≈_ : Sub → Sub → Set
A ≈ B = A ≤ B × B ≤ A

_∧_ _∨_ : Sub → Sub → Sub
(_ , R) ∧ (_ , S) = _ , stack R S
(_ , R) ∨ (_ , S) = _ , joinC R S

dim : Sub → ℕ
dim (_ , R) = Solve.nullity R

isLattice : IsLattice _≈_ _≤_ _∨_ _∧_
isLattice = record
  { isPartialOrder = record
    { isPreorder = record
      { isEquivalence = record
          { refl = (λ _ k → k) , (λ _ k → k)
          ; sym = λ (p , r) → r , p
          ; trans = λ (p , r) (p′ , r′) → (λ v k → p′ v (p v k)) , (λ v k → r v (r′ v k)) }
      ; reflexive = λ (p , _) → p
      ; trans = λ p r v k → r v (p v k) }
    ; antisym = _,_ }
  ; supremum = λ (_ , R) (_ , S) →
      (λ v → join-upperˡ R S v) , (λ v → join-upperʳ R S v) , λ (_ , C) hR hS → join-least R S C hR hS
  ; infimum = λ (_ , R) (_ , S) →
      (λ v → stack-top R S v) , (λ v → stack-bottom R S v) , λ (_ , C) hR hS v k → stack-kernel R S v (hR v k) (hS v k)
  }

subspaces : Lattice 0ℓ 0ℓ 0ℓ
subspaces = record { Carrier = Sub; _≈_ = _≈_; _≤_ = _≤_; _∨_ = _∨_; _∧_ = _∧_; isLattice = isLattice }

open import Lattice.Valued subspaces using (Valuation)

-- Dimension is a valuation: monotone (`nullity-mono`) and modular.
dimension : Valuation
dimension = record
  { val = dim
  ; val-mono = λ {(_ , R)} {(_ , S)} h → nullity-mono R S h
  ; modular = λ (_ , R) (_ , S) → modular-nullity R S }
