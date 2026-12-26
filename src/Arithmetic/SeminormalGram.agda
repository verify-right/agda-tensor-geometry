{-# OPTIONS --safe --without-K #-}
-- The Gram determinant of the standard polytabloids and the norms of the orthogonal eigenvectors.
--
-- Shape a × k; b₀, …, b_{n−1} are the standard polytabloids in increasing lex order of their words, G(i, j) = ⟨bᵢ, bⱼ⟩, and
-- Fᵢ = Σ_{s≥i} c(i, s) bₛ are the orthogonal eigenvectors of `Arithmetic.JucysMurphyEigenbasis`.
--
-- Theorem (`gram-determinant`).  ∏ᵢ c(i, i)² · det G = ∏ᵢ ⟨Fᵢ, Fᵢ⟩.
-- Proof.  (C G Cᵀ)(i, j) = ⟨Fᵢ, Fⱼ⟩ for the coefficient matrix C.  This matrix is diagonal, because the Fᵢ are orthogonal, and
-- C is upper triangular, so det C = det Cᵀ = ∏ᵢ c(i, i).
-- All c(i, i) are nonzero, so the equation determines det G.
--
-- `examples/python/seminormal_gram.py` checks the equation for small rectangles.
-- The argument is the Gram–Schmidt determinant formula of `Lattice.GramDeterminantProduct`, here without division.
module Arithmetic.SeminormalGram where

open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Fin.Base using (Fin; zero; suc; _<_)
open import Data.List.Base using (List)
open import Data.List.Relation.Unary.Any using (Any)
open import Data.List.Relation.Unary.AllPairs using (AllPairs)
open import Data.Product.Base using (proj₁)
open import Data.Integer.Base as ZB using (ℤ; +_; _*_)
import Data.Integer.Properties as Z
open import Relation.Nullary using (¬_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂)
open import Algebra.Bundles using (CommutativeRing)

private module R = CommutativeRing Z.+-*-commutativeRing

open import Algebra.Properties.CommutativeMonoid.Sum R.+-commutativeMonoid using (sum-cong-≋)
import Algebra.Properties.CommutativeSemigroup R.*-commutativeSemigroup as CS
open import Matrix.Base R.semiring using (Matrix; _·_)
open import Matrix.Determinant Z.+-*-commutativeRing using (det; det-mul)
open import Matrix.Determinant.Transpose Z.+-*-commutativeRing using (det-transpose)
open import Matrix.Determinant.Triangular Z.+-*-commutativeRing using (prod; prod-cong; upper)
open import Tensor.WordBasis using (inner)
open import Arithmetic.SpechtStandard using (StdTab; _≈π_)
open import Arithmetic.SpechtStandardBasis using (module Basis)
open import Arithmetic.JucysMurphyEigenvector using (inner-comm; inner-combination)
open import Arithmetic.JucysMurphyEigenbasis using (module Eigenbasis)

private
  prod-* : ∀ {n} (f g : Fin n → ℤ) → prod f * prod g ≡ prod (λ i → f i * g i)
  prod-* {zero} f g = refl
  prod-* {suc n} f g = trans (CS.medial (f zero) (prod (λ i → f (suc i))) (g zero) (prod (λ i → g (suc i))))
    (cong (f zero * g zero *_) (prod-* (λ i → f (suc i)) (λ i → g (suc i))))

module Gram (a k : ℕ) (ts : List (StdTab a k)) (nodup : AllPairs (λ s t → ¬ s ≈π t) ts)
  (complete : ∀ s → Any (s ≈π_) ts) where

  open Basis a k ts nodup complete using (b) renaming (m to n)
  open Eigenbasis a k ts nodup complete using (coefficients; F; F-leading; F-orthogonal)

  G : Matrix n n
  G i j = inner (b i) (b j)

  norm : Fin n → ℤ
  norm i = inner (F i) (F i)

  private
    C Cᵀ : Matrix n n
    C = coefficients
    Cᵀ i j = coefficients j i

    entry : ∀ i j → (C · (G · Cᵀ)) i j ≡ inner (F i) (F j)
    entry i j = sym (trans (inner-combination (C i) b (F j)) (sum-cong-≋ {n} (λ s → cong (C i s *_) (row s))))
      where
      row : ∀ s → inner (b s) (F j) ≡ (G · Cᵀ) s j
      row s = trans (inner-comm (b s) (F j)) (trans (inner-combination (C j) b (b s))
        (sum-cong-≋ {n} (λ r → trans (Z.*-comm (C j r) (inner (b r) (b s))) (cong (_* C j r) (inner-comm (b r) (b s))))))

    det-C : det C ≡ prod (λ i → C i i)
    det-C = upper C (λ i j → proj₁ (F-leading i) j)

    det-diagonal : det (C · (G · Cᵀ)) ≡ prod norm
    det-diagonal = trans (upper (C · (G · Cᵀ)) (λ i j j<i → trans (entry i j) (trans (inner-comm (F i) (F j)) (F-orthogonal j i j<i))))
      (prod-cong (λ i → entry i i))

  gram-determinant : prod (λ i → coefficients i i * coefficients i i) * det G ≡ prod norm
  gram-determinant = trans (cong (_* det G) (sym (prod-* (λ i → C i i) (λ i → C i i))))
    (trans (cong₂ (λ x y → x * y * det G) (sym det-C) (trans (sym det-C) (sym (det-transpose C))))
      (trans (CS.xy∙z≈x∙zy (det C) (det Cᵀ) (det G))
        (trans (cong (det C *_) (sym (det-mul G Cᵀ))) (trans (sym (det-mul C (G · Cᵀ))) det-diagonal))))
