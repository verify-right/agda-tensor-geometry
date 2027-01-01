{-# OPTIONS --safe --without-K #-}
-- The framed-lift response summed over the samples of a finite law, in one shared window.
--
-- Each sample s : Fin N gives column scores x s of the framed lift W (for instance the sign-sum samples of the two
-- sites). All samples share V, the frames, the budgets (u, c₀) and the grid (B, d, H). If H bounds every sample's
-- window (`width s ≤ H`, the computable width of `ProductLossTransfer.Family`), then
--     δ · loss(Σₛ base_s, Σₛ at-place_s) ≤ credit(Σₛ base_s, Σₛ row_s, Σₛ column_s)
-- (`sampled`): `FramedLiftResponse.Lift.Budgeted.Response.response` per sample, then `SampledResponse.summed`.
module Arithmetic.FramedLiftSampled where

open import Data.Nat.Base as ℕ using (ℕ; _^_)
open import Data.Fin.Base using (Fin)
open import Data.List.Base using (List)
open import Data.List.Relation.Unary.Unique.Propositional using (Unique)
open import Data.Product.Base using (_,_)
open import Data.Integer.Base as Z using (ℤ; ∣_∣; +_; 0ℤ)
import Data.Integer.Properties as IP
open import Relation.Binary.PropositionalEquality using (_≢_)
open import Algebra.Bundles using (CommutativeRing)
open import Matrix.Base (CommutativeRing.semiring IP.+-*-commutativeRing) using (Matrix; _·_; _≋_; I)
open import Matrix.Determinant IP.+-*-commutativeRing using (det)
open import Arithmetic.MinorProductBound using (sumN)
open import Arithmetic.PrefixValuationBound using (wsum)
open import Arithmetic.PrimeBudget using (Primes)
open import Arithmetic.PrimeLogLedger using (weight)
open import Arithmetic.PrimeProfileLoss using (loss; credit)
open import Arithmetic.SampledResponse using (summed)
import Arithmetic.FramedLiftWeighted as FLW
import Arithmetic.FramedLiftResponse as FLR

module _ {r m : ℕ} (V : Matrix r m)
  (G : Fin r → Matrix 2 2) (fr : Fin r → Fin 2 → Fin 3) (left : ∀ j → FLW.Left (G j , fr j))
  (fc : Fin m → Fin 2 → Fin 3)
  (u : Fin r → ℕ) (c₀ : Fin m → ℕ) (L : ℕ) (qs : List ℕ) (ps : Primes qs) (us : Unique qs)
  (Columns : ∀ i → sumN (λ j → ∣ V j i Z.* + (2 ^ u j) ∣) ^ L ℕ.≤ 2 ^ c₀ i)
  {k : ℕ} (i : Fin k → Fin r) (j : Fin k → Fin m) (vz : det (λ a b → V (i a) (j b)) ≢ 0ℤ)
  (back : ∀ a → (FLR.Lift.E′ V G fr left fc a · G a) ≋ I)
  (H′ : Fin m → Matrix 2 2) (hH : ∀ b → (H′ b · FLR.Lift.E V G fr left fc b) ≋ I)
  (t δ : ℕ) {N : ℕ} (x : Fin N → Fin (m ℕ.* 2) → ℤ) where

  module R (s : Fin N) = FLR.Lift.Budgeted.Response V G fr left fc u c₀ L qs ps us Columns (x s) i j vz back H′ hH t δ

  module _ (B d H : ℕ) (fits : ∀ s → R.width s ℕ.≤ H) where

    base row column : Fin N → ℤ
    place : Fin N → ℕ → ℤ
    base s = R.Sample.base s B d H
    place s = R.Sample.at-place s B d H
    row s = R.Sample.row s B d H
    column s = R.Sample.column s B d H

    sampled : + δ Z.* loss (weight L) qs (wsum base) (λ q → wsum (λ s → place s q))
      Z.≤ credit t δ (wsum base) (wsum row) (wsum column)
    sampled = summed (weight L) qs t δ base row column place (λ s → R.response s B d H (fits s))
