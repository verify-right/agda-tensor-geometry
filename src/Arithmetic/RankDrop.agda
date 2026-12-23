{-# OPTIONS --safe --without-K #-}
-- Cleared rank-drop bound (reform of Arithmetic Tensor Geometry Done Right, Theorem 13.3, with the
-- prime-product budget p^{#{j : p ∣ d_j}}).
--
-- Let U A V = D be a Smith certificate with pivots d₁,…,d_r (`pivots`, the diagonal entries suc d of the `pivot`
-- constructors). For a prime p the p-defect of the diagonal is  #{j : p ∣ d_j}  (`Arithmetic.PrimeDefect`; here
-- `count`, which needs no primality). Over 𝔽_p this count is the rank loss of D, so q − rank(A mod p) once the
-- rank bridge is available (not proved here; see `Arithmetic.PrimeDefect`).
--   `count-divides`   p ^ count p ds ∣ ∏ ds                        (each p-divisible entry contributes a factor p)
--   `count≤weight`    count p ds ≤ v_p(∏ ds)                         (the defect is at most the valuation)
--   `count-budget`    ∏_{p ∈ qs} p ^ count p ds ∣ ∏ ds  for distinct primes qs
--   `rank-drop`       r^r · b² ≤ T^r  for b = ∏_{p∈qs} p^{count p (pivots)} and any nonzero r×r minor,
--                      T = Σ A(m,c)², via `Arithmetic.SmithAMGM`.
-- This is not a corollary of `Arithmetic.RankLossBudget.rank-loss-budget`, which bounds Eto's budget for tensor
-- powers by the energy; here the budget is the exact prime-product of the Smith diagonal.
module Arithmetic.RankDrop where

open import Data.Nat.Base as N using (NonZero; ℕ; zero; suc; _*_; _^_; _≤_)
import Data.Nat.Properties as NP
open import Data.Nat.Divisibility using (_∣_; ∣-trans; ∣⇒≤; *-monoˡ-∣; n∣m*n; *-pres-∣; ∣-refl; _∣?_)
open import Data.Nat.Primality using (Prime)
open import Data.Fin.Base using (Fin)
open import Data.Vec.Base using (Vec; []; _∷_)
open import Data.List.Relation.Unary.Unique.Propositional using (Unique)
open import Data.Integer.Base using (ℤ; +_; +≤+)
import Data.Integer.Properties as Z
open import Function.Bundles using (module Equivalence)
open import Relation.Nullary.Decidable using (yes; no)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; cong; subst)
open import Matrix.Determinant Z.+-*-commutativeRing using (det)
open import Integer.Smith using (Smith; Result; no-rows; no-cols; zeros; pivot)
open import Arithmetic.Saturation using (pivots)
open import Arithmetic.MatrixIndex using (index; smith-order)
open import Arithmetic.SmithMinor using (module Certificate)
open import Arithmetic.PrimeBudget using (Primes; budget; base; combine)
open import Arithmetic.SmithAMGM using (module Bound)
open import Algebra.SelectedSum using (Injective)
open import Arithmetic.SmithHadamard using (module Comparison)
open import Group.ExactIndex using (positive)
import NumberTheory.Valuation
open NumberTheory.Valuation using ()
import Arithmetic.PrimeDefect as PD

-- The pivot diagonal, in order.
pivotVec : ∀ {m n} {D} (s : Smith {m} {n} D) → Vec ℕ (pivots s)
pivotVec (no-rows _) = []
pivotVec (no-cols _) = []
pivotVec (zeros _ _) = []
pivotVec (pivot d _ _ _ s) = suc d ∷ pivotVec s

prod : ∀ {k} → Vec ℕ k → ℕ
prod [] = 1
prod (m ∷ ds) = m * prod ds

index-prod : ∀ {m n} {D} (s : Smith {m} {n} D) → index s ≡ prod (pivotVec s)
index-prod (no-rows _) = refl
index-prod (no-cols _) = refl
index-prod (zeros _ _) = refl
index-prod (pivot d _ _ _ s) = cong (suc d *_) (index-prod s)

-- #{j : p ∣ d_j}
count : ∀ {k} → ℕ → Vec ℕ k → ℕ
count p [] = 0
count p (m ∷ ds) with p ∣? m
... | yes _ = suc (count p ds)
... | no _ = count p ds

count-divides : ∀ {k} p (ds : Vec ℕ k) → p ^ count p ds ∣ prod ds
count-divides p [] = ∣-refl
count-divides p (m ∷ ds) with p ∣? m
... | yes p∣m = *-pres-∣ p∣m (count-divides p ds)
... | no _ = ∣-trans (count-divides p ds) (n∣m*n m)

-- Agreement with the Tor-order count of `PrimeDefect`.
count≡defect : ∀ {k} p (pp : Prime p) (ds : Vec ℕ k) → count p ds ≡ PD.defect p pp ds
count≡defect p pp [] = refl
count≡defect p pp (m ∷ ds) with p ∣? m
... | yes _ = cong suc (count≡defect p pp ds)
... | no _ = count≡defect p pp ds

-- The defect is at most the valuation.
count≤weight : ∀ {k} q (ds : Vec ℕ k) .{{nz : NonZero (prod ds)}} →
  count (base q) ds ≤ NumberTheory.Valuation.valuation q (prod ds)
count≤weight q ds = Equivalence.to (divides⇔ (factorize (prod ds)) (count (base q) ds)) (count-divides (base q) ds)
  where open NumberTheory.Valuation q using (divides⇔; factorize)

module _ {m n} {A} (s : Result {m} {n} A) where
  open Certificate s using (r; d)
  ds = pivotVec (Result.normal s)

  count-budget : ∀ {qs} → Primes qs → Unique qs → budget (λ q → count (base q) ds) qs ∣ d
  count-budget {qs} ps us = subst (budget (λ q → count (base q) ds) qs ∣_) (sym (index-prod (Result.normal s)))
    (combine {prod ds} {qs} (λ q → count (base q) ds) ps us (λ q _ → count-divides (base q) ds))

  module Selected (i : Fin r → Fin m) (j : Fin r → Fin n) (inj-i : Injective i) (inj-j : Injective j) where
    open Bound A i j inj-i inj-j using (T; M; amgm-bound)
    private module C = Comparison.Selected s i j

    rank-drop : ∀ {qs} → Primes qs → Unique qs → det M ≢ + 0 →
      let b = budget (λ q → count (base q) ds) qs in r ^ r * (b * b) ≤ T ^ r
    rank-drop {qs} ps us ne = amgm-bound b (Z.≤-trans (+≤+ (NP.*-mono-≤ b≤d b≤d)) (C.index-bound ne))
      where
      b = budget (λ q → count (base q) ds) qs
      b≤d : b ≤ d
      b≤d = ∣⇒≤ {{positive (smith-order s)}} (count-budget ps us)
