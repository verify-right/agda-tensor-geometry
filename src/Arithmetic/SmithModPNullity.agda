{-# OPTIONS --safe --without-K #-}
-- Rank of a Smith diagonal reduced modulo a prime.
--
-- Let D be an integer matrix in Smith form with pivots d₁,…,d_r (`Integer.Smith.Smith`, `Arithmetic.RankDrop.pivotVec`).
-- Over 𝔽_p the reduction `reduce-matrix D` has nullity (n − r) + #{j : p ∣ d_j}: the columns past the pivots
-- vanish, and a pivot column vanishes exactly when p ∣ d_j (`smith-sparse`, by induction on the Smith structure
-- with `Arithmetic.SparseCorner.corner-sparse₁` and `corner-sparse₀`). With rank + nullity = n this gives
--     `rank-diagonal`:   rank(D mod p) + #{j : p ∣ d_j} = r.
open import Data.Nat.Base using (ℕ)
open import Data.Nat.Primality using (Prime)
open import Modular.Base using (modulus)
module Arithmetic.SmithModPNullity (k : ℕ) (prime : Prime (modulus k)) where

open import Data.Nat.Base using (suc; zero; _+_; _∸_; _≤_; z≤n; s≤s)
import Data.Nat.Properties as NP
open import Data.Nat.Divisibility using (_∣_; _∣?_; m%n≡0⇒n∣m; n∣m⇒m%n≡0)
open import Data.Fin.Base using (Fin; toℕ) renaming (zero to fzero; suc to fsuc)
import Data.Fin.Properties as FP
open import Data.Fin.Properties using (_≟_)
open import Data.Integer.Base as Z using (ℤ; +_)
import Data.Integer.Properties as ZP
open import Data.Sum.Base using (inj₁; inj₂)
open import Data.Product.Base using (_,_)
open import Algebra.Bundles using (CommutativeRing)
open import Data.Empty using (⊥-elim)
open import Relation.Nullary.Decidable using (Dec; yes; no)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong)
open import Integer.Smith using (Smith; no-rows; no-cols; zeros; pivot)
open import Arithmetic.Saturation using (pivots)
open import Arithmetic.RankDrop using (pivotVec; count)
open import Arithmetic.FinPrimeField k prime using (F; reduce; 𝟘; isCommutativeRing; inverse; nontrivial)
open import Arithmetic.ModPHom k prime using (modp; toℕ-reduce)
open import Arithmetic.ModPMatrix k prime using (reduce-matrix)
open import LinearAlgebra.Elimination isCommutativeRing _≟_ inverse using (module Solve)
open import Arithmetic.SparseCorner isCommutativeRing inverse nontrivial
import Matrix.Base (CommutativeRing.semiring ZP.+-*-commutativeRing) as ZM
open import Matrix.Corner ZP.+-*-commutativeRing using (corner)

private
  p : ℕ
  p = modulus k

-- p ∣ m exactly when m reduces to zero.
∣⇒zero : ∀ {m} → p ∣ m → reduce m ≡ 𝟘
∣⇒zero {m} d = FP.toℕ-injective (trans (toℕ-reduce m) (n∣m⇒m%n≡0 m p d))

zero⇒∣ : ∀ {m} → reduce m ≡ 𝟘 → p ∣ m
zero⇒∣ {m} e = m%n≡0⇒n∣m m p (trans (sym (toℕ-reduce m)) (cong toℕ e))

-- Columns of the reduced diagonal that vanish: those past the pivots and those with p ∣ d_j.
step : ∀ {d} → Dec (p ∣ suc d) → ℕ → ℕ
step (yes _) z = suc z
step (no _) z = z

zeroCols : ∀ {m n} {D : ZM.Matrix m n} → Smith D → ℕ
zeroCols {n = n} (no-rows _) = n
zeroCols (no-cols _) = 0
zeroCols {n = n} (zeros _ _) = n
zeroCols (pivot d _ _ _ s) = step {d} (p ∣? suc d) (zeroCols s)

smith-sparse : ∀ {m n} {D : ZM.Matrix m n} (s : Smith D) → Sparse (reduce-matrix D) (zeroCols s)
smith-sparse (no-rows A) = record
  { pos = λ j → j ; pos-inj = λ e → e ; vanishes = λ () ; locate = λ j → inj₁ (j , refl) }
smith-sparse (no-cols A) = record
  { pos = λ () ; pos-inj = λ { {()} } ; vanishes = λ i () ; locate = λ () }
smith-sparse (zeros A e) = record
  { pos = λ j → j ; pos-inj = λ e → e ; vanishes = λ i j → cong modp (e i j) ; locate = λ j → inj₁ (j , refl) }
smith-sparse {D = A} (pivot d D e dv s) = build (p ∣? suc d)
  where
  S = smith-sparse s
  H′ = reduce-matrix A
  build : (dec : Dec (p ∣ suc d)) → Sparse H′ (step dec (zeroCols s))
  build (yes dv′) = corner-sparse₀ (reduce-matrix D) H′ (reduce (suc d))
    (cong modp (e fzero fzero)) (λ j → cong modp (e fzero (fsuc j))) (λ i → cong modp (e (fsuc i) fzero))
    (λ i j → cong modp (e (fsuc i) (fsuc j))) S (∣⇒zero dv′)
  build (no ndv) = corner-sparse₁ (reduce-matrix D) H′ (reduce (suc d))
    (cong modp (e fzero fzero)) (λ j → cong modp (e fzero (fsuc j))) (λ i → cong modp (e (fsuc i) fzero))
    (λ i j → cong modp (e (fsuc i) (fsuc j))) S (λ z → ndv (zero⇒∣ z))

pivots≤columns : ∀ {m n} {D : ZM.Matrix m n} (s : Smith D) → pivots s ≤ n
pivots≤columns (no-rows _) = z≤n
pivots≤columns (no-cols _) = z≤n
pivots≤columns (zeros _ _) = z≤n
pivots≤columns (pivot _ _ _ _ s) = s≤s (pivots≤columns s)

zeroCols-count : ∀ {m n} {D : ZM.Matrix m n} (s : Smith D) → zeroCols s ≡ (n ∸ pivots s) + count p (pivotVec s)
zeroCols-count {n = n} (no-rows _) = sym (NP.+-identityʳ n)
zeroCols-count (no-cols _) = refl
zeroCols-count {n = n} (zeros _ _) = sym (NP.+-identityʳ n)
zeroCols-count (pivot d D e dv s) with p ∣? suc d
... | yes _ = trans (cong suc (zeroCols-count s)) (sym (NP.+-suc _ _))
... | no _ = zeroCols-count s

-- rank(D mod p) + #{j : p ∣ d_j} = r.
rank-diagonal : ∀ {m n} {D : ZM.Matrix m n} (s : Smith D) →
  Solve.rank (reduce-matrix D) + count p (pivotVec s) ≡ pivots s
rank-diagonal {n = n} {D} s = NP.+-cancelʳ-≡ (n ∸ pivots s) _ _
  (trans (trans (NP.+-assoc (Solve.rank H) cnt t) (trans (cong (λ w → Solve.rank H + w) (NP.+-comm cnt t))
    (trans (cong (λ w → Solve.rank H + w) (sym (zeroCols-count s)))
      (trans (cong (λ w → Solve.rank H + w) (sym (sparse-nullity′ (smith-sparse s)))) (trans (Solve.rank-nullity H) (sym (NP.m+[n∸m]≡n (pivots≤columns s)))))))) refl)
  where
  H = reduce-matrix D
  cnt = count p (pivotVec s)
  t = n ∸ pivots s
