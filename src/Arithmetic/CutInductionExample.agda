{-# OPTIONS --safe --without-K #-}
-- Leaves 1 and 2 under a parent 4. Both leaves are nonnegative, so the
-- parent is, and discarding either leaf keeps 1 ≤ 4 and 2 ≤ 4.
module Arithmetic.CutInductionExample where

open import Data.Nat.Base using (ℕ; _+_; _≤_; z≤n; s≤s)
import Data.Nat.Properties as NP
open import Relation.Binary.PropositionalEquality using (_≡_; refl; subst)
open import Arithmetic.CutInduction
  _+_ _≤_ 0 NP.≤-trans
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

parent : 0 ≤ e t
parent = nonnegative e leaves split t

keep-left : 1 ≤ e t
keep-left = retainˡ e leaves split (leaf 1) (leaf 2) (leaves 2)

keep-right : 2 ≤ e t
keep-right = retainʳ e leaves split (leaf 1) (leaf 2) (leaves 1)

value : e t ≡ 4
value = refl
