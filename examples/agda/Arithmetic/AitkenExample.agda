{-# OPTIONS --safe --without-K #-}
-- Regression values for the Aitken–Frobenius count of standard Young tableaux, by `refl`.
module Arithmetic.AitkenExample where

open import Data.Nat.Base using (ℕ; zero; suc; z≤n; s≤s)
open import Data.Vec.Base using (Vec; []; _∷_)
open import Data.Vec.Relation.Unary.Linked using ([-]; _∷_)
open import Data.Nat.Properties using (≤-refl)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Arithmetic.YoungDiagram

-- Shapes as partitions of at most three rows; partitions with fewer rows are padded with zeros.
p22 : Partition 2
p22 = (2 ∷ 2 ∷ []) , (≤-refl ∷ [-])

p32 : Partition 2
p32 = (3 ∷ 2 ∷ []) , (s≤s (s≤s z≤n) ∷ [-])

p33 : Partition 2
p33 = (3 ∷ 3 ∷ []) , (≤-refl ∷ [-])

p42 : Partition 2
p42 = (4 ∷ 2 ∷ []) , (s≤s (s≤s z≤n) ∷ [-])

p222 : Partition 3
p222 = (2 ∷ 2 ∷ 2 ∷ []) , (≤-refl ∷ ≤-refl ∷ [-])

syt-22 : #SYT p22 ≡ 2
syt-22 = refl

syt-32 : #SYT p32 ≡ 5
syt-32 = refl

syt-33 : #SYT p33 ≡ 5
syt-33 = refl

syt-42 : #SYT p42 ≡ 9
syt-42 = refl

syt-222 : #SYT p222 ≡ 5
syt-222 = refl

syt-pad : #SYT (pad p42) ≡ 9
syt-pad = refl
