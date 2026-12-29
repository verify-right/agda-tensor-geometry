{-# OPTIONS --safe --without-K #-}
-- Primitive minor height H_k(A) = U_k(A) / D_k(A) of an integer matrix (D_k the gcd, U_k the maximum of the
-- absolute values of the k×k minors), written without division as cross-multiplied inequalities.
--
-- Submultiplicativity (Cauchy–Binet): if D_k(AB) > 0 then
--   H_k(AB) ≤ (n C k) · H_k(A) · H_k(B)
-- for A of size m×n and B of size n×l. Division-free form: U_k(AB)·D_k(A)·D_k(B) ≤ (n C k)·U_k(A)·U_k(B)·D_k(AB).
-- Source of the two ingredients: `Arithmetic.MinorProductBound` (D_k(A)D_k(B) ∣ D_k(AB), U_k(AB) ≤ c·U_k(A)U_k(B)),
-- `Arithmetic.IncreasingWordCount` (c = n C k).
module Arithmetic.MinorHeight where

open import Data.Nat.Base as ℕ using (ℕ; _*_; _≤_; _<_)
open import Data.Nat.Base using (NonZero)
import Data.Nat.Properties as NP
open import Data.Nat.Divisibility using (∣⇒≤)
open import Data.Nat.Combinatorics using (_C_)
open import Relation.Binary.PropositionalEquality using (subst)
import Data.Integer.Properties as Z
import Algebra.Bundles
open import Matrix.Base (Algebra.Bundles.CommutativeRing.semiring Z.+-*-commutativeRing) using (Matrix; _·_)
open import Arithmetic.TorsionDeterminantalDivisor using (minors-gcd)
open import Arithmetic.MinorProductBound using (minors-max; minors-gcd-product; minors-max-product)
open import Arithmetic.IncreasingWordCount using (count≡C)

minor-height-submultiplicative : ∀ {m n l} (A : Matrix m n) (B : Matrix n l) k → 0 < minors-gcd (A · B) k →
  minors-max (A · B) k * (minors-gcd A k * minors-gcd B k) ≤ ((n C k) * (minors-max A k * minors-max B k)) * minors-gcd (A · B) k
minor-height-submultiplicative {n = n} A B k pos = NP.*-mono-≤
  (subst (λ c → minors-max (A · B) k ≤ c * (minors-max A k * minors-max B k)) (count≡C n k) (minors-max-product A B k))
  (∣⇒≤ {{ℕ.>-nonZero pos}} (minors-gcd-product A B k))
