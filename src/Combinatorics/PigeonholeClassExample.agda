{-# OPTIONS --safe --without-K #-}
-- Pigeonhole for the colouring i ↦ i mod 8 of {0,…,63}: some class has at least 64/8 elements.
module Combinatorics.PigeonholeClassExample where

open import Data.Fin.Base using (Fin; toℕ)
open import Data.Fin.Properties using (_≟_)
open import Data.List.Base using (List; allFin; length; _∷_; [])
open import Data.List.Membership.Propositional.Properties using (∈-allFin)
open import Data.List.Relation.Unary.All using (universal)
open import Data.Nat.Base using (ℕ; _*_; _≤_)
open import Data.Nat.DivMod using (_mod_)
open import Data.Nat.Properties using (≤-refl)
open import Data.Product.Base using (_,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

colour : Fin 64 → Fin 8
colour i = toℕ i mod 8

open import Combinatorics.PigeonholeClass colour _≟_

pts : List (Fin 64)
pts = allFin 64

cover : _
cover = universal (λ x → ∈-allFin (colour x)) pts

-- The theorem: some colour j has 64 ≤ 8 · count j.
big : _
big = pigeonhole pts (Data.Fin.Base.zero) (Data.List.Base.drop 1 (allFin 8)) cover
  where open import Data.Fin.Base using (zero)

-- Computation: each class has exactly 8 elements, and the bound for class 0 holds with equality.
class0 : count (Data.Fin.Base.zero) pts ≡ 8
class0 = refl

bound0 : length pts ≤ 8 * count (Data.Fin.Base.zero) pts
bound0 = ≤-refl
