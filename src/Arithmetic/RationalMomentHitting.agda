{-# OPTIONS --safe --without-K #-}
-- Rational hitting set on the integer moment curve.
--
-- Specialization of `Arithmetic.MomentCurveHitting` to R = ℚ and the scalars 0, 1, …, N−1 embedded as rationals
-- (`Arithmetic.RationalNodes.nodes`, the scalars of `Arithmetic.RationalScalarSupply`). Distinct rationals have unit
-- differences, so the list is `Sep`.
--
-- `hit-integer`: given k functionals fs j on ℚ^d, each with a nonzero coefficient, and N > k·(d−1), there is an
-- integer i < N such that the curve point (1, i, …, i^{d−1}) lies on none of the hyperplanes ker (fs j).
-- The witness is an integer, hence of height ≤ N−1, with denominator 1 (`Arithmetic.RationalScalarSupply`).
-- Count: N > k·(d−1) scalars are used; for d = 2 this is N > k. No claim is made about |F| > R versus |F| > R+1, and
-- the rational witness is not identified with a dyadic one.
module Arithmetic.RationalMomentHitting where

open import Data.Nat.Base using (ℕ; zero; suc; _<_; _≤_; _+_; z≤n; s≤s; pred)
open import Data.Nat.Base using () renaming (_*_ to _*ℕ_)
import Data.Nat.Properties as NP
open import Data.Integer.Base using (+_)
open import Data.Fin.Base using (Fin)
open import Data.List.Base using (length)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Product.Base using (Σ; _×_; _,_)
open import Data.Rational.Base using (ℚ; 0ℚ)
open import Relation.Nullary using (¬_)
import Data.Rational.Properties as Q
open import Relation.Binary.PropositionalEquality using (_≡_; refl; subst; cong; sym)
import Arithmetic.IntegerRational as IR
open import Arithmetic.RationalNodes using (nodes; length-nodes; sep-nodes)
open import Arithmetic.MomentCurveHitting Q.+-*-commutativeRing Q._≟_ using (value; Nonzero; hit)

-- Membership in `nodes` gives an integer index below the end of the range.
∈-nodes : ∀ k m {a} → a ∈ nodes k m → Σ ℕ (λ i → a ≡ IR.ι (+ i) × i < k + m)
∈-nodes k zero ()
∈-nodes k (suc m) (here e) = k , e , subst (k <_) (sym (NP.+-suc k m)) (s≤s (NP.m≤m+n k m))
∈-nodes k (suc m) (there a∈) with ∈-nodes (suc k) m a∈
... | i , e , lt = i , e , subst (i <_) (sym (NP.+-suc k m)) lt

hit-integer : ∀ {d k} (fs : Fin k → Fin d → ℚ) → (∀ j → Nonzero (fs j)) → ∀ N → k *ℕ pred d < N →
              Σ ℕ (λ i → i < N × (∀ j → ¬ value (fs j) (IR.ι (+ i)) ≡ 0ℚ))
hit-integer fs nz N big with hit fs nz (sep-nodes 0 N) (subst (_ <_) (sym (length-nodes 0 N)) big)
... | a , a∈ , ok with ∈-nodes 0 N a∈
... | i , refl , lt = i , lt , ok
