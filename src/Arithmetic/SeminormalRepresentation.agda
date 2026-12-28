{-# OPTIONS --safe --without-K #-}

-- Young's seminormal representation of the symmetric group, as a homomorphism to matrices.
--
-- Fix a partition shape with n cells.  Let v_0, …, v_{N−1} be the seminormal basis of its rational Specht module
-- (`Arithmetic.SeminormalBasis`).  A permutation σ acts on functions of tabloids by (σ f)(r) = f(r ∘ σ), and
-- ρ(σ) is the matrix of this action: column i holds the coordinates of σ v_i.  Results:
--   * `permuted-spanned`: the span of the seminormal vectors is closed under every permutation;
--   * `ρ-action`: σ v_i = Σ_j ρ(σ)_ji v_j, and `ρ-unique`: no other matrix has this property;
--   * `ρ-cong`, `ρ-id`, `ρ-∘`, `ρ-inverse`: ρ respects equality of permutations, ρ(1) = 1, ρ(στ) = ρ(σ) ρ(τ) and
--     ρ(σ⁻¹) ρ(σ) = 1, where (στ)(x) = σ(τ(x));
--   * `ρ-homomorphism`: these laws as a homomorphism of monoids;
--   * `ρ-adjacent`: ρ((x x+1)) is the transpose of `Arithmetic.SeminormalMatrix.transpositionMatrix`;
--   * `ρ-word`: ρ of a product of adjacent transpositions is the product of their matrices.
-- The transpose occurs because row i of `transpositionMatrix` holds the coordinates of the image of v_i.  With
-- rows, products are reversed (`rowMatrix-∘`).
--
-- Proof.  Every permutation is a product of transpositions (`Data.Fin.Permutation.Transposition.List`), and the
-- span is closed under transpositions.  So σ v_i has coordinates.  Coordinates are unique, so the
-- matrix of a composite is the product of the matrices.  The Coxeter presentation is not needed.
--
-- Reference: A. Vershik, A. Okounkov, A new approach to the representation theory of the symmetric groups II,
-- https://arxiv.org/abs/math/0503040, §6, Prop. 6.1 (the matrices of the adjacent transpositions).

module Arithmetic.SeminormalRepresentation where

open import Algebra.Bundles using (CommutativeRing)
open import Algebra.Bundles.Raw using (RawMonoid)
open import Algebra.Morphism.Structures using (module MonoidMorphisms)
open import Data.Fin.Base using (Fin; toℕ)
open import Data.Fin.Permutation as FP using (Permutation′; _⟨$⟩ʳ_; _∘ₚ_)
import Data.Fin.Permutation.Components as PC
open import Data.Fin.Permutation.Transposition.List using (TranspositionList; eval; decompose; eval-decompose)
import Data.Fin.Properties as FinP
open import Data.List.Base using (List; []; _∷_)
open import Data.Nat.Base using (suc)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Rational.Base as ℚ using (ℚ)
import Data.Rational.Properties as QP
open import Function.Base using (_∘_)
open import Level using (0ℓ)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂)
open import Relation.Nullary using (Dec; yes; no)

open import Matrix.Base (CommutativeRing.semiring QP.+-*-commutativeRing)
  using (Matrix; _·_; _≋_; _ᵀ; I; ≋-refl; ≋-sym; ≋-trans; ·-cong)
open import Matrix.Transpose (CommutativeRing.commutativeSemiring QP.+-*-commutativeRing) using (·-transpose)

open import Arithmetic.ColumnReadOrder using (Shape; size)
open import Arithmetic.FunctionBasis using
  (combine; Represents; represents; represents-id; represents-∘; represents-unique)
open import Arithmetic.GarnirWiring using (colLen)
open import Arithmetic.JointEigenvectorProjection using (linearCombination; Spanned; spanned-cong; spanned-term)
open import Arithmetic.RowDescent using (Partition)
open import Arithmetic.SeminormalBasis using
  (dimension; tableauAt; basis; basis-extensional; basis-independent; seminormalCoordinates; seminormalCoordinates-value)
open import Arithmetic.SeminormalMatrix using (transpositionMatrix; matrix-represents)
open import Arithmetic.SeminormalSpan using (seminormal; monic-extensional; transpose-spanned)
open import Arithmetic.SeminormalVector using (seminormal-vector)
open import Arithmetic.TabloidDominance using (Tabloid)

private
  -- the transposition (i i) is the identity
  transpose-self : ∀ {n} (i z : Fin n) → PC.transpose i i z ≡ z
  transpose-self = PC.transpose[i,i,j]≡j

  identity-transpose : ∀ {n} → I {n} ᵀ ≋ I
  identity-transpose Fin.zero    Fin.zero    = refl
  identity-transpose Fin.zero    (Fin.suc j) = refl
  identity-transpose (Fin.suc i) Fin.zero    = refl
  identity-transpose (Fin.suc i) (Fin.suc j) = identity-transpose i j

-- the product of permutations: (σ ⊙ τ)(x) = σ(τ(x))
infixr 9 _⊙_
_⊙_ : ∀ {n} → Permutation′ n → Permutation′ n → Permutation′ n
σ ⊙ τ = τ ∘ₚ σ

-- a pair x, x + 1
AdjacentPair : (cs : Shape) → Set
AdjacentPair cs = Σ (Fin (size cs) × Fin (size cs)) (λ (x , y) → toℕ y ≡ suc (toℕ x))

-- the product (x₁ x₁+1)(x₂ x₂+1)⋯ of a word
wordPermutation : ∀ cs → List (AdjacentPair cs) → Permutation′ (size cs)
wordPermutation cs []                  = FP.id
wordPermutation cs (((x , y) , _) ∷ w) = FP.transpose x y ⊙ wordPermutation cs w

module _ (cs : Shape) (P : Partition cs) where
  private
    n = size cs
    ℓ = colLen cs 0
    N = dimension cs P

    Functions : Set
    Functions = Tabloid ℓ n → ℚ

    InSpan : Functions → Set
    InSpan = Spanned (seminormal cs P)

  -- the action on functions of tabloids
  permute : Permutation′ n → Functions → Functions
  permute σ f r = f (r ∘ (σ ⟨$⟩ʳ_))

  ----------------------------------------------------------------------
  -- The span is closed under permutations

  spanned-extensional : ∀ {f} → InSpan f → ∀ {r s : Tabloid ℓ n} → (∀ x → r x ≡ s x) → f r ≡ f s
  spanned-extensional (l , h) {r} {s} e = trans (h r) (trans (terms l) (sym (h s)))
    where
    terms : ∀ l → linearCombination (seminormal cs P) l r ≡ linearCombination (seminormal cs P) l s
    terms []                  = refl
    terms ((q , (t , st)) ∷ l) = cong₂ (λ a b → q ℚ.* a ℚ.+ b)
      (monic-extensional cs P t (proj₁ (seminormal-vector cs P t st)) e) (terms l)

  private
    transposed-spanned : ∀ i j {f} → InSpan f → InSpan (λ r → f (r ∘ PC.transpose i j))
    transposed-spanned i j {f} h = cases (i FinP.≟ j)
      where
      cases : Dec (i ≡ j) → InSpan (λ r → f (r ∘ PC.transpose i j))
      cases (no i≢j) = transpose-spanned cs P i j i≢j h
      cases (yes i≡j) = spanned-cong (seminormal cs P)
        (λ r → spanned-extensional h (λ z → cong r (trans (cong (λ k → PC.transpose i k z) (sym i≡j)) (transpose-self i z)))) h

    list-spanned : ∀ (l : TranspositionList n) {f} → InSpan f → InSpan (permute (eval l) f)
    list-spanned []            h = h
    list-spanned ((i , j) ∷ l) h = list-spanned l (transposed-spanned i j h)

  permuted-spanned : ∀ σ {f} → InSpan f → InSpan (permute σ f)
  permuted-spanned σ h = spanned-cong (seminormal cs P)
    (λ r → spanned-extensional h (λ x → cong r (sym (eval-decompose σ x)))) (list-spanned (decompose σ) h)

  private
    image-spanned : ∀ σ i → InSpan (permute σ (basis cs P i))
    image-spanned σ i = permuted-spanned σ (spanned-term (seminormal cs P) (tableauAt cs P i))

  ----------------------------------------------------------------------
  -- Matrices

  -- row i holds the coordinates of σ v_i
  rowMatrix : Permutation′ n → Matrix N N
  rowMatrix σ i = seminormalCoordinates cs P (image-spanned σ i)

  rowMatrix-represents : ∀ σ → Represents (basis cs P) (rowMatrix σ) (λ r → r ∘ (σ ⟨$⟩ʳ_))
  rowMatrix-represents σ = represents (λ i → seminormalCoordinates-value cs P (image-spanned σ i))

  rowMatrix-unique : ∀ σ {M} → Represents (basis cs P) M (λ r → r ∘ (σ ⟨$⟩ʳ_)) → M ≋ rowMatrix σ
  rowMatrix-unique σ h = represents-unique (basis cs P) (basis-independent cs P) h (rowMatrix-represents σ) (λ _ _ → refl)

  rowMatrix-cong : ∀ {σ τ} → σ FP.≈ τ → rowMatrix σ ≋ rowMatrix τ
  rowMatrix-cong {σ} {τ} e = represents-unique (basis cs P) (basis-independent cs P)
    (rowMatrix-represents σ) (rowMatrix-represents τ) (λ i r → basis-extensional cs P i (λ x → cong r (e x)))

  rowMatrix-id : rowMatrix FP.id ≋ I
  rowMatrix-id = ≋-sym (rowMatrix-unique FP.id (represents-id (basis cs P)))

  rowMatrix-∘ : ∀ σ τ → rowMatrix (σ ⊙ τ) ≋ rowMatrix τ · rowMatrix σ
  rowMatrix-∘ σ τ = ≋-sym (rowMatrix-unique (σ ⊙ τ)
    (represents-∘ (basis cs P) (rowMatrix-represents τ) (rowMatrix-represents σ)))

  ----------------------------------------------------------------------
  -- The representation

  ρ : Permutation′ n → Matrix N N
  ρ σ = rowMatrix σ ᵀ

  ρ-action : ∀ σ i r → permute σ (basis cs P i) r ≡ combine (basis cs P) (λ j → ρ σ j i) r
  ρ-action σ = Represents.image (rowMatrix-represents σ)

  ρ-unique : ∀ σ (M : Matrix N N) → (∀ i r → permute σ (basis cs P i) r ≡ combine (basis cs P) (λ j → M j i) r) → M ≋ ρ σ
  ρ-unique σ M h j i = rowMatrix-unique σ {M ᵀ} (represents h) i j

  ρ-cong : ∀ {σ τ} → σ FP.≈ τ → ρ σ ≋ ρ τ
  ρ-cong {σ} {τ} e i j = rowMatrix-cong {σ} {τ} e j i

  ρ-id : ρ FP.id ≋ I
  ρ-id = ≋-trans (λ i j → rowMatrix-id j i) identity-transpose

  ρ-∘ : ∀ σ τ → ρ (σ ⊙ τ) ≋ ρ σ · ρ τ
  ρ-∘ σ τ = ≋-trans (λ i j → rowMatrix-∘ σ τ j i) (·-transpose (rowMatrix τ) (rowMatrix σ))

  ρ-inverse : ∀ σ → ρ (FP.flip σ) · ρ σ ≋ I
  ρ-inverse σ = ≋-trans (≋-sym (ρ-∘ (FP.flip σ) σ)) (≋-trans (ρ-cong {FP.flip σ ⊙ σ} {FP.id} (λ _ → FP.inverseˡ σ)) ρ-id)

  permutationMonoid : RawMonoid 0ℓ 0ℓ
  permutationMonoid = record { Carrier = Permutation′ n ; _≈_ = FP._≈_ ; _∙_ = _⊙_ ; ε = FP.id }

  matrixMonoid : RawMonoid 0ℓ 0ℓ
  matrixMonoid = record { Carrier = Matrix N N ; _≈_ = _≋_ ; _∙_ = _·_ ; ε = I }

  ρ-homomorphism : MonoidMorphisms.IsMonoidHomomorphism permutationMonoid matrixMonoid ρ
  ρ-homomorphism = record
    { isMagmaHomomorphism = record
      { isRelHomomorphism = record { cong = λ {σ} {τ} → ρ-cong {σ} {τ} } ; homo = ρ-∘ }
    ; ε-homo = ρ-id }

  ----------------------------------------------------------------------
  -- Adjacent transpositions

  ρ-adjacent : ∀ {x y : Fin n} (xy : toℕ y ≡ suc (toℕ x)) → ρ (FP.transpose x y) ≋ transpositionMatrix cs P xy ᵀ
  ρ-adjacent {x} {y} xy i j = sym (rowMatrix-unique (FP.transpose x y) (matrix-represents cs P xy) j i)

  wordMatrix : List (AdjacentPair cs) → Matrix N N
  wordMatrix []             = I
  wordMatrix ((_ , xy) ∷ w) = transpositionMatrix cs P xy ᵀ · wordMatrix w

  ρ-word : ∀ w → ρ (wordPermutation cs w) ≋ wordMatrix w
  ρ-word []                       = ρ-id
  ρ-word (((x , y) , xy) ∷ w) i j = trans (ρ-∘ τ σ i j)
    (·-cong {A = ρ τ} {A′ = transpositionMatrix cs P xy ᵀ} {B = ρ σ} {B′ = wordMatrix w} (ρ-adjacent xy) (ρ-word w) i j)
    where
    τ σ : Permutation′ n
    τ = FP.transpose x y
    σ = wordPermutation cs w
