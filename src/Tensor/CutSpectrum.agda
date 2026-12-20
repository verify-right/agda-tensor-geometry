{-# OPTIONS --safe --without-K #-}
-- Matrix rank is a spectral point on matrices over a finite field 𝔽_q.
--
-- A matrix A restricts to B (A ≼ B) when A ≈ L·B·R for some matrices L, R. Rank is
--   * monotone:        rank (L·A·R) ≤ rank A                     (`mono`, `rank-mono`),
--   * additive:        rank (A ⊕ B) = rank A + rank B            (`rank-diag`),
--   * multiplicative:  rank (A ⊗ B) = rank A · rank B            (`LinearAlgebra.KroneckerRank.kronecker-rank`),
-- and ⊕, ⊗ preserve restriction (`diag-mono`, `⊗-mono`). Here A ⊕ B is the block diagonal `diag A B`.
-- `mono` composes the two product inequalities rank (X·Y) ≤ rank X, rank Y. `rank-diag` follows the proof of
-- `kronecker-rank`: the rank factorizations A = F·R and one-sided inverses G·A·S = I (`LinearAlgebra.RowBasis`)
-- give diag A B = diag F F′ · diag R R′ and diag G G′ · diag A B · diag S S′ = I.
-- For matrices rank decides restriction: rank A ≤ rank B implies A ≼ B (`from-rank`), by padding the
-- factorization of A through the one-sided inverses of B. Consequently, if rank Y < rank X then no positive
-- Kronecker power of X restricts to the same power of Y (`power-obstruction`).
-- A tensor flattening across a cut gives a matrix; the flattening rank is a spectral point on tensors once the
-- flattening is shown to send tensor restriction, ⊕ and ⊗ to matrix restriction, diag and the Kronecker product, up
-- to row and column permutations. That client obligation is not proved here; `Tensor.CutSpectrumExample` shows why
-- one cut does not decide restriction for three parties.
-- References: Horn and Johnson, Topics in Matrix Analysis (1991), Theorem 4.2.15 (rank of a Kronecker product);
-- V. Strassen, The asymptotic spectrum of tensors, J. Reine Angew. Math. 384 (1988), 102–152,
-- https://doi.org/10.1515/crll.1988.384.102 (spectral points; flattening ranks as examples); Euclidean geometry in the
-- asymptotic spectrum of tensors, §2.1 and Lemma 2.2,
-- https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Euclidean-geometry-in-the-asymptotic-spectrum-of-tensors-November-24-2026/paper.pdf
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
module Tensor.CutSpectrum {q : ℕ}
  {_⊕_ _⊗_ : Fin q → Fin q → Fin q} {⊖_ : Fin q → Fin q} {𝟘 𝟙 : Fin q}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (nontrivial : 𝟙 ≢ 𝟘) where

open import Data.Nat.Base as N using (_+_; _*_; _^_; _≤_; _<_)
open import Data.Nat.Properties using (≤-trans; ≤-reflexive; ≤-antisym; <⇒≱; ^-monoˡ-<; m+[n∸m]≡n)
open import Data.Fin.Properties using (_≟_)
import Data.Fin.Base as Fin
open import Data.Product.Base using (Σ; _,_; proj₁; proj₂)
open import Relation.Nullary using (¬_)
open import Relation.Binary.PropositionalEquality using (refl; sym; trans; cong; cong₂; subst; subst₂)
open import Algebra.Bundles using (CommutativeRing)
open import LinearAlgebra.Elimination isField _≟_ inverse using (Matrix; Field; module Solve)
open CommutativeRing Field using (0#; +-identityʳ; +-identityˡ) renaming (_+_ to _+ᶠ_)
import Matrix.Kronecker (CommutativeRing.commutativeSemiring Field) as KR
open import Matrix.BlockCat (CommutativeRing.semiring Field) using (vcat; hcat; vcat-·; ·-hcat; hcat-vcat; vcat-cong; hcat-cong)
open import Matrix.BlockDiagonal Field using (bd-I)
open import Freyd.RingBridge Field using (zero-·)
open import LinearAlgebra.ImageCount isField inverse nontrivial using (_∙_; module Product)
open import LinearAlgebra.TensorKernel isField inverse nontrivial
  using (_≈_; ≈-trans; ≈-sym; ∙-assoc; ∙-congˡ; ∙-congʳ; Id-left; Id-right)
open import LinearAlgebra.RankTranspose isField inverse nontrivial using (Id; rank-identity)
open import LinearAlgebra.RankPreimage isField inverse nontrivial using (rank-cong)
open import LinearAlgebra.RankSum isField inverse nontrivial using (rank-through)
open import LinearAlgebra.RowBasis isField inverse nontrivial using (module Factorization)
open import LinearAlgebra.KroneckerRank isField inverse nontrivial using (rank-productˡ; kronecker-rank)

private
  ≈-refl : ∀ {m n} {A : Matrix m n} → A ≈ A
  ≈-refl _ _ = refl

  Id≋I : ∀ k → Id k ≈ KR.I {k}
  Id≋I (N.suc k) Fin.zero Fin.zero = refl
  Id≋I (N.suc k) Fin.zero (Fin.suc j) = refl
  Id≋I (N.suc k) (Fin.suc i) Fin.zero = refl
  Id≋I (N.suc k) (Fin.suc i) (Fin.suc j) = Id≋I k i j

------------------------------------------------------------------------
-- Restriction and monotonicity

infix 4 _≼_
-- A ≼ B: A is obtained from B by row and column operations, A ≈ L·B·R.
_≼_ : ∀ {m n m′ n′} → Matrix m n → Matrix m′ n′ → Set
_≼_ {m} {n} {m′} {n′} A B = Σ (Matrix m m′) λ L → Σ (Matrix n′ n) λ R → (L ∙ B) ∙ R ≈ A

≼-refl : ∀ {m n} (A : Matrix m n) → A ≼ A
≼-refl {m} {n} A = Id m , Id n , ≈-trans (Id-right (Id m ∙ A)) (Id-left A)

≼-trans : ∀ {m n m′ n′ m″ n″} {A : Matrix m n} {B : Matrix m′ n′} {C : Matrix m″ n″} → A ≼ B → B ≼ C → A ≼ C
≼-trans {C = C} (L , R , e) (L′ , R′ , e′) = L ∙ L′ , R′ ∙ R ,
  ≈-trans (∙-congˡ (R′ ∙ R) (∙-assoc L L′ C))
  (≈-trans (≈-sym (∙-assoc (L ∙ (L′ ∙ C)) R′ R))
  (≈-trans (∙-congˡ R (∙-assoc L (L′ ∙ C) R′))
  (≈-trans (∙-congˡ R (∙-congʳ L e′)) e)))

mono : ∀ {m n m′ n′} (L : Matrix m m′) (A : Matrix m′ n′) (R : Matrix n′ n) → Solve.rank ((L ∙ A) ∙ R) ≤ Solve.rank A
mono L A R = ≤-trans (Product.rank-productʳ (L ∙ A) R) (rank-productˡ L A)

rank-mono : ∀ {m n m′ n′} {A : Matrix m n} {B : Matrix m′ n′} → A ≼ B → Solve.rank A ≤ Solve.rank B
rank-mono {B = B} (L , R , e) = subst (_≤ Solve.rank B) (rank-cong e) (mono L B R)
