{-# OPTIONS --safe --without-K #-}
-- Matrix rank over a finite field is invariant under permutations of rows and columns.
--
-- A row permutation σ does not change the kernel {x : Mx = 0}, since it only reorders the
-- equations.  A column permutation of M is a row permutation of the transpose, and
-- rank Mᵀ = rank M (`LinearAlgebra.RankTranspose.rank-transpose`, row rank = column rank;
-- S. Lang, Linear Algebra, 3rd ed., Ch. IV, Thm 3.1).
-- Result: `rank-perm`, equal rank for M i j ≡ N (σ i) (τ j) with σ, τ bijections.
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
module Tensor.RankPermutation {q : ℕ}
  {_⊕_ _⊗_ : Fin q → Fin q → Fin q} {⊖_ : Fin q → Fin q} {𝟘 𝟙 : Fin q}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → _⊗_ x y ≡ 𝟙)
  (nontrivial : 𝟙 ≢ 𝟘) where

open import Data.Fin.Properties using (_≟_)
open import Relation.Binary.PropositionalEquality using (refl; sym; trans; cong)
open import Algebra.Bundles using (CommutativeRing)
open import LinearAlgebra.Elimination isField _≟_ inverse using (Matrix; Field; Kernel; dot; module Solve)
open import LinearAlgebra.RankPreimage isField inverse nontrivial using (rank-same-kernel)
open import LinearAlgebra.RankTranspose isField inverse nontrivial using (rank-transpose; _ᵀ)
open import Algebra.Properties.CommutativeMonoid.Sum (CommutativeRing.+-commutativeMonoid Field) using (sum-cong-≋)

-- A bijection between Fin m and Fin n, with explicit inverse.
record Bij (m n : ℕ) : Set where
  field
    to   : Fin m → Fin n
    from : Fin n → Fin m
    from∘to : ∀ i → from (to i) ≡ i
    to∘from : ∀ j → to (from j) ≡ j

private
  module Fd = CommutativeRing Field

dot-rowcong : ∀ {n} (r s x : Fin n → Fin q) → (∀ j → r j ≡ s j) → dot r x ≡ dot s x
dot-rowcong r s x e = sum-cong-≋ (λ j → cong (Fd._* x j) (e j))

-- Row permutation: the kernel is unchanged.
rank-rowperm : ∀ {m n} (σ : Bij m m) (M N : Matrix m n) →
  (∀ i j → M i j ≡ N (Bij.to σ i) j) → Solve.rank M ≡ Solve.rank N
rank-rowperm σ M N e = rank-same-kernel M N
  (λ x k i → trans (sym (dot-rowcong (M (from i)) (N i) x (λ j → trans (e (from i) j) (cong (λ r → N r j) (to∘from i)))))
                   (k (from i)))
  (λ x k i → trans (dot-rowcong (M i) (N (to i)) x (e i)) (k (to i)))
  where open Bij σ

rank-perm : ∀ {m n} (σ : Bij m m) (τ : Bij n n) (M N : Matrix m n) →
  (∀ i j → M i j ≡ N (Bij.to σ i) (Bij.to τ j)) → Solve.rank M ≡ Solve.rank N
rank-perm {m} {n} σ τ M N e =
  trans (sym (rank-transpose M))
    (trans (rank-rowperm τ (M ᵀ) (N′ ᵀ) (λ j i → e i j))
      (trans (rank-transpose N′) (rank-rowperm σ N′ N (λ i j → refl))))
  where
  N′ : Matrix m n
  N′ i j = N (Bij.to σ i) j
