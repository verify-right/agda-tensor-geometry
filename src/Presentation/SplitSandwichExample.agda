{-# OPTIONS --safe --without-K #-}
-- The sandwich on the split extension 0 → ℤ/p → ℤ/p ⊕ ℤ/p → ℤ/p → 0.
--
-- Types: inv A = inv C = (1), inv B = (1, 1) = inv A ⊕ inv C. The certificate of
-- `Arithmetic.ExactSequenceSandwich` is the generic `Arithmetic.SortedMerge.split-certificate`; the lower
-- bound α ⊕ β = μ is attained (`merge`), so the split extension is the lower extreme of the sandwich.
-- Compare `Presentation.SandwichExample`, where the nonsplit extension has type (2, 0) and the lower bound is
-- strict. Equality of types is a statement about invariant factors, not a splitting certificate; this
-- example is split by construction.
module Presentation.SplitSandwichExample where

open import Data.List.Base using (List; []; _∷_)
open import Data.Nat.Base using (z≤n)
open import Data.Integer.Base using (ℤ; +_; +≤+)
open import Data.List.Relation.Unary.All using ([]; _∷_)
open import Data.List.Relation.Unary.Linked using ([-])
open import Relation.Binary.PropositionalEquality as PE using (_≡_; refl)
open import Arithmetic.Majorization using (P)
open import Arithmetic.SortedConcat using (_⊕_)
open import Arithmetic.ExactSequenceSandwich using (Certificate; module Bounds)
open import Arithmetic.SortedMerge using (split-certificate)

α β μ : List ℤ
α = + 1 ∷ []
β = + 1 ∷ []
μ = + 1 ∷ + 1 ∷ []

merge : α ⊕ β ≡ μ
merge = refl

cert : Certificate α β (α ⊕ β)
cert = split-certificate α β refl [-] [-] (+≤+ z≤n ∷ []) (+≤+ z≤n ∷ [])

open Bounds cert

lower-at-1 : P 1 (α ⊕ β) ≡ + 1
lower-at-1 = refl
