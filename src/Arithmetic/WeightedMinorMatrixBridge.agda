{-# OPTIONS --safe --without-K #-}
-- The weighted-minor comparison for the k-minors of an integer matrix.
--
-- Let A be an m × n integer matrix with column scores x. A basis is a selection (I, J) of k rows and
-- k columns with det A_{I,J} ≠ 0; its score is Σ_b x(J_b) and its size is |det A_{I,J}|. The valuation
-- v p n is the exponent of p in n for p ≥ 2 (0 for n = 0 and for p < 2); it satisfies p^(v p n) ∣ n
-- (`vp-div`), by `NumberTheory.Valuation.divides⇔`, which needs no primality.
-- Theorem (`matrix-product-divides`): if a nonzero k-minor B attains the maximal score J₀, and for
-- distinct primes p the numbers Δ_p bound the p-adic objective, x B − v_p(det B) ≤ Δ_p for all
-- nonzero k-minors B, with Δ_p + e_p = J₀, then ∏ p^(e_p) divides |det B|. This is
-- `WeightedMinorComparison.Comparison.product-divides` for this basis set. The numbers Δ_p are the
-- maximal scores D_k of `Arithmetic.PrefixMatrixBound`, computed with the valuation v_p.
module Arithmetic.WeightedMinorMatrixBridge where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _^_; NonZero; ≢-nonZero)
open import Data.Nat.Divisibility using (_∣_; divides; 1∣_)
open import Data.Fin.Base using (Fin)
open import Data.Integer.Base as ℤ using (ℤ; +_)
import Data.Integer.Properties as ZP
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.List.Base using (List)
open import Data.List.Relation.Unary.All using (All)
open import Data.List.Relation.Unary.AllPairs using (AllPairs)
open import Data.Nat.Primality using (Prime)
open import Data.Nat.Properties as NP using (≤-refl)
open import Function.Bundles using (Equivalence)
open import Relation.Nullary using (Dec)
open import Relation.Nullary using (yes; no)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; cong; sym; trans)
open import Algebra.Bundles using (CommutativeRing)
open import Matrix.Base (CommutativeRing.semiring ZP.+-*-commutativeRing) using (Matrix)
open import Matrix.Determinant ZP.+-*-commutativeRing using (det)
open import Arithmetic.PrefixValuationBound using (wsum)
open import Arithmetic.WeightedMinorComparison using (module Comparison; ∏)
import NumberTheory.Valuation as NV

-- p-adic exponent of a natural number.
vpD : ∀ q n → Dec (n ≡ 0) → ℕ
vpD q n (yes _) = 0
vpD q n (no nz) = NV.valuation q n {{≢-nonZero nz}}

vp : ℕ → ℕ → ℕ
vp zero n = 0
vp (suc zero) n = 0
vp (suc (suc q)) n = vpD q n (n NP.≟ 0)

vpD-div : ∀ q n (dc : Dec (n ≡ 0)) → suc (suc q) ^ vpD q n dc ∣ n
vpD-div q n (yes refl) = divides 0 refl
vpD-div q n (no nz) = Equivalence.from (NV.divides⇔ q (NV.factorize q n {{≢-nonZero nz}}) (NV.valuation q n {{≢-nonZero nz}})) ≤-refl

vp-div : ∀ p n → p ^ vp p n ∣ n
vp-div zero n = 1∣ n
vp-div (suc zero) n = 1∣ n
vp-div (suc (suc q)) n = vpD-div q n (n NP.≟ 0)

module _ {m n : ℕ} (k : ℕ) (A : Matrix m n) (x : Fin n → ℤ) where

  Minor : (Fin k → Fin m) → (Fin k → Fin n) → ℤ
  Minor I J = det (λ a b → A (I a) (J b))

  -- Selections of k rows and k columns with nonzero minor.
  Basis : Set
  Basis = Σ ((Fin k → Fin m) × (Fin k → Fin n)) (λ s → Minor (proj₁ s) (proj₂ s) ≢ + 0)

  score : Basis → ℤ
  score ((I , J) , _) = wsum (λ b → x (J b))

  size : Basis → ℕ
  size ((I , J) , _) = ℤ.∣ Minor I J ∣

  open Comparison score size vp (λ B p → vp-div p (size B))

  matrix-product-divides : ∀ {B J₀} (Δ : ℕ → ℤ) (e : ℕ → ℕ) {ps} → All Prime ps → AllPairs _≢_ ps →
    score B ≡ J₀ →
    All (λ p → (Δ p ℤ.+ + e p ≡ J₀) × (score B ℤ.- + vp p (size B) ℤ.≤ Δ p)) ps →
    ∏ e ps ∣ size B
  matrix-product-divides {B} {J₀} Δ e {ps} = product-divides {B} {J₀} Δ e {ps}
