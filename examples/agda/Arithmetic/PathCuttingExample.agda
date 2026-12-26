{-# OPTIONS --safe --without-K #-}
-- Regression for `Arithmetic.PathCutting`: the prefix sums of the counting identity are checked by `refl` against the
-- enumerations of `Arithmetic.SYTEnumeration`.
--
--   (2,2) = 2²:   #SYT = 2 = Σ_μ #SYT_m(μ)·#SSYT_n((2,2)/μ)  for (n,m) = (2,2), (3,1), (1,3);
--   (3,3) = 3²:   #SYT = 5, and the shape (3,2) ⊆ 3² has #SYT = 5, cut at m = 3 and m = 2.

module Arithmetic.PathCuttingExample where

open import Data.Nat.Base using (zero; suc; z≤n; s≤s; _+_; _*_)
open import Data.Vec.Base using ([]; _∷_)
open import Data.Vec.Relation.Unary.Linked using ([-]; _∷_)
open import Data.List.Base using (length)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Arithmetic.YoungDiagram
open import Arithmetic.SYTEnumeration
open import Arithmetic.SkewTableaux
open import Arithmetic.RectangularSYT using (rect)
open import Arithmetic.PathCutting

p32 : Partition 2
p32 = (3 ∷ 2 ∷ []) , (s≤s (s≤s z≤n) ∷ [-])

-- (2,2): the enumeration has 2 elements, and so does every cut
enum-22 : length (enum-SYT 4 (rect 2 2)) ≡ 2
enum-22 = refl

cut-22-2-2 : sumParts 2 2 (λ μ → cnt 2 μ * cntSkew 2 μ (rect 2 2)) ≡ 2
cut-22-2-2 = refl

cut-22-3-1 : sumParts 2 2 (λ μ → cnt 1 μ * cntSkew 3 μ (rect 2 2)) ≡ 2
cut-22-3-1 = refl

cut-22-1-3 : sumParts 2 2 (λ μ → cnt 3 μ * cntSkew 1 μ (rect 2 2)) ≡ 2
cut-22-1-3 = refl

-- the theorem instance
prefix-22 : #SYT (rect 2 2) ≡ sumParts 2 2 (λ μ → cnt 2 μ * cntSkew 2 μ (rect 2 2))
prefix-22 = prefix-rect 2 2 2 2 refl

-- (3,3): 5 tableaux
enum-33 : length (enum-SYT 6 (rect 2 3)) ≡ 5
enum-33 = refl

cut-33-3-3 : sumParts 2 3 (λ μ → cnt 3 μ * cntSkew 3 μ (rect 2 3)) ≡ 5
cut-33-3-3 = refl

cut-33-4-2 : sumParts 2 3 (λ μ → cnt 2 μ * cntSkew 4 μ (rect 2 3)) ≡ 5
cut-33-4-2 = refl

-- the shape (3,2) inside 3²: 5 tableaux
enum-32 : length (enum-SYT 5 p32) ≡ 5
enum-32 = refl

cut-32-2-3 : sumParts 2 3 (λ μ → cnt 3 μ * cntSkew 2 μ p32) ≡ 5
cut-32-2-3 = refl

cut-32-3-2 : sumParts 2 3 (λ μ → cnt 2 μ * cntSkew 3 μ p32) ≡ 5
cut-32-3-2 = refl

cut-32 : cnt 5 p32 ≡ sumParts 2 3 (λ μ → cnt 2 μ * cntSkew 3 μ p32)
cut-32 = cut-count 3 2 3 p32 (s≤s (s≤s (s≤s z≤n)) ∷ s≤s (s≤s z≤n) ∷ [])
  where open import Data.Vec.Relation.Unary.All using (_∷_; [])
