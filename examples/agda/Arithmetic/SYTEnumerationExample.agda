{-# OPTIONS --safe --without-K #-}
-- Regression for `Arithmetic.SYTEnumeration`: the enumerations of the tableaux of shapes (2,2), (3,2), (2,2,2)
-- have 2, 5, 5 elements (hook length formula: 4!/(3·2·2·1) = 2, 5!/(4·3·1·2·1) = 5, 6!/(4·3·3·2·2·1) = 5).

module Arithmetic.SYTEnumerationExample where

open import Data.Nat.Base using (zero; suc; z≤n; s≤s; _≤_)
open import Data.Nat.Properties using (≤-refl)
open import Data.Vec.Base using ([]; _∷_)
open import Data.Vec.Relation.Unary.Linked using ([-]; _∷_)
open import Data.List.Base using (length)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Arithmetic.YoungDiagram
open import Arithmetic.SYTEnumeration

p22 : Partition 2
p22 = (2 ∷ 2 ∷ []) , (≤-refl ∷ [-])

p32 : Partition 2
p32 = (3 ∷ 2 ∷ []) , (s≤s (s≤s z≤n) ∷ [-])

p222 : Partition 3
p222 = (2 ∷ 2 ∷ 2 ∷ []) , (≤-refl ∷ ≤-refl ∷ [-])

enum-22 : length (enum-SYT 4 p22) ≡ 2
enum-22 = refl

enum-32 : length (enum-SYT 5 p32) ≡ 5
enum-32 = refl

enum-222 : length (enum-SYT 6 p222) ≡ 5
enum-222 = refl

-- consistency with the recursion for the numbers
cnt-22 : cnt 4 p22 ≡ 2
cnt-22 = refl
