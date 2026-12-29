{-# OPTIONS --safe --without-K #-}
-- A = [2 1] over ℤ with column scores x = (3, 0). The bases are the two columns, with
-- |det| = 2 and 1. Then J₀ = 3 (column 1), Δ₂ = max(3 − 1, 0 − 0) = 2, so the loss at 2 is
-- J₀ − Δ₂ = 1 and 2¹ divides det = 2. The unweighted Smith factor of A is 1, yet the labelled
-- comparison is nontrivial.
module Arithmetic.WeightedMinorComparisonExample where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _^_)
import Data.Nat.Properties as NP
open import Data.Nat.Divisibility using (_∣_; 1∣_; divides)
open import Data.Nat.Primality using (Prime; prime?)
open import Relation.Nullary.Decidable using (from-yes)
open import Data.Integer.Base as ℤ using (ℤ; +_; _≤_)
open import Data.Bool.Base using (Bool; true; false)
open import Data.List.Base using ([]; _∷_)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.List.Relation.Unary.AllPairs using (AllPairs; []; _∷_)
open import Data.Product.Base using (_,_)
open import Relation.Nullary using (yes; no)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Arithmetic.WeightedMinorComparison

x : Bool → ℤ
x true = + 3
x false = + 0

d : Bool → ℕ
d true = 2
d false = 1

v : ℕ → ℕ → ℕ
v p n with p NP.≟ 2 | n NP.≟ 2
... | yes _ | yes _ = 1
... | _ | _ = 0

vdiv : ∀ B p → p ^ v p (d B) ∣ d B
vdiv true p with p NP.≟ 2
... | yes refl = divides 1 refl
... | no _ = 1∣ 2
vdiv false p with p NP.≟ 2
... | yes refl = 1∣ 1
... | no _ = 1∣ 1

open Comparison x d v vdiv

two-prime : Prime 2
two-prime = from-yes (prime? 2)

result : 2 ^ 1 ℕ.* 1 ∣ d true
result = product-divides {B = true} (λ _ → + 2) (λ _ → 1) (two-prime ∷ []) ([] ∷ []) refl
  ((refl , ℤ.+≤+ (ℕ.s≤s (ℕ.s≤s ℕ.z≤n))) ∷ [])
