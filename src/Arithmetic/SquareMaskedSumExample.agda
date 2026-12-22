{-# OPTIONS --safe --without-K #-}
-- masked-sum over ℕ.
-- L = 0 and q = 1: both sides are the empty sum, hence 0.
-- q = 2, L = 1 and h₀ = zero: the selected entry is 4 and the other fibre is 0,
-- so the sum is 4.
module Arithmetic.SquareMaskedSumExample where

open import Data.Nat.Base using (ℕ; _*_)
open import Data.Nat.Properties using (+-*-commutativeSemiring)
open import Data.Fin.Base using (Fin; zero; suc; combine)
open import Data.Empty using (⊥-elim)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; trans)
open import Algebra.Bundles using (module CommutativeSemiring)
open import Matrix.Base (CommutativeSemiring.semiring +-*-commutativeSemiring) using (sum)
open import Arithmetic.SquareMaskedSum +-*-commutativeSemiring using (masked-sum)

-- No secondary index. The off-diagonal premise does not apply.
G₀ : Fin (1 * 0) → ℕ
G₀ ()

empty-off : ∀ (h : Fin 1) (i : Fin 0) → h ≢ zero → G₀ (combine h i) ≡ 0
empty-off _ () _

empty : sum G₀ ≡ sum (λ i → G₀ (combine (zero {0}) i))
empty = masked-sum (zero {0}) G₀ empty-off

selected-empty : sum (λ i → G₀ (combine (zero {0}) i)) ≡ 0
selected-empty = refl

empty-value : sum G₀ ≡ 0
empty-value = trans empty selected-empty

-- Selected fibre 4. The other primary label is zero.
G : Fin (2 * 1) → ℕ
G zero    = 4
G (suc _) = 0

distinct : suc (zero {0}) ≢ zero {1}
distinct ()

row-off : ∀ (h : Fin 2) (i : Fin 1) → h ≢ zero {1} → G (combine h i) ≡ 0
row-off zero _ ne = ⊥-elim (ne refl)
row-off (suc zero) zero _ = refl
row-off (suc zero) (suc ()) _
row-off (suc (suc ())) _ _

mismatch-zero : G (combine (suc (zero {0})) (zero {0})) ≡ 0
mismatch-zero = row-off (suc (zero {0})) (zero {0}) distinct

row : sum G ≡ sum {1} (λ (i : Fin 1) → G (combine {2} {1} (zero {1}) i))
row = masked-sum {2} {1} (zero {1}) G row-off

selected-row : sum {1} (λ (i : Fin 1) → G (combine {2} {1} (zero {1}) i)) ≡ 4
selected-row = refl

row-value : sum G ≡ 4
row-value = trans row selected-row
