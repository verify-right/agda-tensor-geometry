{-# OPTIONS --safe --without-K #-}
-- The determinant tensor Δ_a ∈ (ℤ^a)^{⊗a} in the word basis.
--
-- Δ_a = Σ_{σ ∈ S_a} sgn(σ) e_{σ(1)} ⊗ … ⊗ e_{σ(a)}. Its coefficient at the word w ∈ {1..a}^a is
-- ε(w) of `Matrix.Determinant.Sign`: sgn(w) if w is a permutation and 0 if w repeats a letter
-- (so the sum over permutations equals the sum over all words). Conventions:
--   * a tensor x : Word a d → ℤ is the vector of coefficients of Σ_w x(w) e_w; the inner product
--     is ⟨x, y⟩ = Σ_w x(w) y(w) (`Word.Basis.inner`);
--   * a matrix g : Fin a → Fin a → ℤ acts on e_j by g e_j = Σ_i g(i, j) e_i, so g^{⊗d} acts on
--     coefficients by (g^{⊗d} x)(w) = Σ_v (∏ᵢ g(w_i, v_i)) x(v)   (`act-power`; the matrix of g^{⊗d} is the
--     d-fold Kronecker power of g, ∏ᵢ g(w_i, v_i) = `term (map g w) v`).
-- Results:
--   * `norm-Δ`:      ‖Δ_a‖² = a!, the number of injective words of length a (`Word.InjectiveCount.box-ε²`);
--   * `covariance`:  g^{⊗a} Δ_a = det(g) · Δ_a for every a×a integer matrix g,
--     i.e. Σ_v (∏ᵢ g(w_i, v_i)) ε(v) = ε(w) det g. It is the alternation of D under row exchange
--     (`Matrix.Determinant.square-alternating`), the same argument as `Matrix.Determinant.det-mul`.
-- Source: the determinant tensor and its norm in Chen–Yuan, arXiv:2611.28474v2 (theorem numbers
-- not checked here); Leibniz expansion as in S. Lang, Algebra, Ch. XIII §4.
module Tensor.DeterminantTensor where

open import Data.Nat.Base as ℕ using (ℕ; _!)
import Data.Nat.Properties as NP
open import Data.Vec.Base using (map)
open import Data.Vec.Properties using (tabulate-allFin)
open import Data.Integer.Base as ZB using (ℤ; +_; _*_)
import Data.Integer.Properties as Z
open import Relation.Binary.PropositionalEquality using (_≡_; sym; trans; cong)
open import Algebra.Bundles using (CommutativeRing)

private module R = CommutativeRing Z.+-*-commutativeRing

open import Matrix.Determinant Z.+-*-commutativeRing
  using (box; term; D; det; D-alternating)
open import Matrix.Determinant.Sign Z.+-*-commutativeRing
  using (ε; square-alternating)
open import Matrix.Base R.semiring using (Matrix)
open import Algebra.Alternating Z.+-*-commutativeRing using (alt-map)
open import Word.Basis using (Word; inner)
open import Word.InjectiveCount using (ff; box-ε²; ff-factorial)

------------------------------------------------------------------------
-- The tensor and its action

Δ : ∀ a → Word a a → ℤ
Δ a = ε

-- (g^{⊗d} x)(w) = Σ_v (∏ᵢ g(wᵢ, vᵢ)) x(v)
act-power : ∀ {a d} → Matrix a a → (Word a d → ℤ) → Word a d → ℤ
act-power g x w = box (λ v → x v * term (map g w) v)

------------------------------------------------------------------------
-- Covariance

covariance : ∀ {a} (g : Matrix a a) (w : Word a a) → act-power g (Δ a) w ≡ ε w * det g
covariance {a} g w = trans (square-alternating (alt-map g (D-alternating a)) w)
  (cong (λ M → ε w * D M) (sym (tabulate-allFin g)))

------------------------------------------------------------------------
-- The norm

-- ‖Δ_a‖² = a!
norm-Δ : ∀ a → inner (Δ a) (Δ a) ≡ + (a !)
norm-Δ a = trans (box-ε² a a) (trans (sym (Z.*-identityʳ (ff a a)))
  (trans (cong (λ t → ff a a * + (t !)) (sym (NP.n∸n≡0 a))) (ff-factorial a a NP.≤-refl)))
