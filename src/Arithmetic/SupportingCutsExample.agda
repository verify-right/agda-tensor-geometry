{-# OPTIONS --safe --without-K #-}
-- The tree of CutInductionExample, with the right leaf discarded and one
-- skipped comparison at the retained leaf. The bound is 1 ≤ 4.
module Arithmetic.SupportingCutsExample where

open import Data.Nat.Base using (ℕ; _+_; _≤_; z≤n)
import Data.Nat.Properties as NP
open import Relation.Binary.PropositionalEquality using (_≡_; refl; subst)
open import Arithmetic.SupportingCuts
  _+_ _≤_ 0 NP.≤-refl NP.≤-trans
  (λ x {y} {z} y≤z → NP.+-monoʳ-≤ x y≤z)
  (λ {x} {y} z x≤y → NP.+-monoˡ-≤ z x≤y)
  NP.+-identityʳ NP.+-comm
  (λ {x} {y} {z} eq le → subst (_≤ z) eq le)
  (λ {x} {y} {z} eq le → subst (x ≤_) eq le)

e : Tree ℕ → ℕ
e (leaf a) = a
e (join l r) = e l + e r + 1

leaves : ∀ a → 0 ≤ e (leaf a)
leaves a = z≤n

split : ∀ l r → e l + e r ≤ e (join l r)
split l r = NP.m≤m+n (e l + e r) 1

t : Tree ℕ
t = join (leaf 1) (leaf 2)

value : e t ≡ 4
value = refl

-- Discard the right leaf. The step at the left leaf is skipped.
path : Chain e (leaf 1) t
path = keepˡ (leaves 2) (skip NP.≤-refl here)

kept : 1 ≤ e t
kept = supporting e leaves split path

same-hull : 1 ≤ e t
same-hull = at-hull e leaves split {leaf 1} {leaf 1} {t} refl path
