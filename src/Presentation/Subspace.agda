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
open import LinearAlgebra.TensorKernelNullity isField inverse nontrivial using (stack-kernel; stack-top; stack-bottom)
open import Matrix.Concat using (vcat)
open import Presentation.Join isField inverse nontrivial using (joinC; join-upperˡ; join-upperʳ; join-least)
open import LinearAlgebra.RankMono isField inverse nontrivial using (nullity-mono)
open import Presentation.RankZero isField inverse nontrivial using (rank-zero)
open import Presentation.Image isField inverse nontrivial using (dot-zeroRow)
open import Presentation.KernelRestriction isField inverse nontrivial using (gap-rank)
open import LinearAlgebra.ImageCount isField inverse nontrivial using (_∙_; module Product)
open import LinearAlgebra.KernelBasis isField inverse nontrivial using (K; Coord; generators-span)
open import LinearAlgebra.Elimination isField _≟_ inverse using (dot; dot-cong)
open import Data.Nat.Properties using (+-cancelʳ-≡; ≤-antisym; +-comm)
open import Relation.Binary.PropositionalEquality using (sym; trans; cong)
import Lattice.Valued
open import LinearAlgebra.Factorization isField _≟_ inverse using (factor?; factor-kernel)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Relation.Nullary.Negation using (¬_)
open import Presentation.JoinDimension isField inverse nontrivial using (modular-nullity)

Sub : Set
Sub = Σ ℕ (λ m → Matrix m n)

_≤_ : Sub → Sub → Set
(_ , R) ≤ (_ , S) = ∀ v → Kernel R v → Kernel S v

_≈_ : Sub → Sub → Set
A ≈ B = A ≤ B × B ≤ A

_∧_ _∨_ : Sub → Sub → Sub
(_ , R) ∧ (_ , S) = _ , vcat R S
(_ , R) ∨ (_ , S) = _ , joinC R S

-- Inclusion is decidable: ker R ⊆ ker S iff the rows of S are combinations of the rows of R.
_≤?_ : ∀ A B → (A ≤ B) ⊎ ¬ (A ≤ B)
(_ , R) ≤? (_ , S) with factor? R S
... | inj₁ f = inj₁ (factor-kernel R S f)
... | inj₂ (i , v , kv , ne) = inj₂ (λ h → ne (h v kv i))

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

-- Strictness: a subspace contained in one of equal dimension equals it.
-- gap-rank gives rank (R K_S) = 0, so R K_S = 0 and R kills every K_S y.
reverse : ∀ {m s} (R : Matrix m n) (S : Matrix s n) →
  (∀ v → Kernel R v → Kernel S v) → Solve.nullity R ≡ Solve.nullity S → ∀ v → Kernel S v → Kernel R v
reverse R S inc eq v kv i = trans (dot-cong (R i) (λ j → sym (generators-span S v kv j)))
  (trans (sym (Product.assoc R (K S) i y)) (dot-zeroRow ((R ∙ K S) i) y (rank-zero (R ∙ K S) r0 i)))
  where
  y = λ l → dot (Coord S l) v
  stack-eq : Solve.nullity (vcat S R) ≡ Solve.nullity R
  stack-eq = ≤-antisym (nullity-mono (vcat S R) R (λ x k → stack-bottom S R x k))
                       (nullity-mono R (vcat S R) (λ x k → stack-kernel S R x (inc x k) k))
  r0 : Solve.rank (R ∙ K S) ≡ 0
  r0 = +-cancelʳ-≡ (Solve.nullity R) _ _
         (trans (cong (Solve.rank (R ∙ K S) ℕ.+_) (sym stack-eq)) (trans (gap-rank S R) (sym eq)))

strict : Lattice.Valued.Strict subspaces dimension
strict {_ , R} {_ , S} h e = h , reverse R S h e
