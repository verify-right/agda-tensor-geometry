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

------------------------------------------------------------------------
-- Aitken's cleared formula  #SYT(ν)·Π b_i! = n!·V(b)  at seven shapes.
-- Both sides are evaluated by `refl`, independently of the proof `aitken`.

open import Data.Nat.Base using (_!; _*_)
open import Arithmetic.AitkenRecursion using (bn; Fb)
open import Arithmetic.AitkenFormula using (Vℕ; aitken)
open import Arithmetic.RectangularSYT using (rect; ballot)

Aitken : ∀ {a} → Partition a → Set
Aitken ν = #SYT ν * Fb (rows ν) ≡ (size (rows ν) !) * Vℕ (bn (rows ν))

p21 : Partition 2
p21 = (2 ∷ 1 ∷ []) , (s≤s z≤n ∷ [-])

p11 : Partition 2
p11 = (1 ∷ 1 ∷ []) , (≤-refl ∷ [-])

p3 : Partition 1
p3 = (3 ∷ []) , [-]

p111 : Partition 3
p111 = (1 ∷ 1 ∷ 1 ∷ []) , (≤-refl ∷ ≤-refl ∷ [-])

a-22 : Aitken p22
a-22 = refl

a-32 : Aitken p32
a-32 = refl

a-21 : Aitken p21
a-21 = refl

a-11 : Aitken p11
a-11 = refl

a-3 : Aitken p3
a-3 = refl

a-111 : Aitken p111
a-111 = refl

a-222 : Aitken p222
a-222 = refl

-- The theorem proves the same statement for every shape.
a-222′ : Aitken p222
a-222′ = aitken p222

-- Padding by a zero row does not change the count or the formula.
a-pad : Aitken (pad p21)
a-pad = refl

-- Ballot numbers: #SYT(3,3) = 5 and #SYT(4,4) = 14.
cat-3 : #SYT (rect 2 3) ≡ 5
cat-3 = refl

cat-4 : #SYT (rect 2 4) ≡ 14
cat-4 = refl

-- 3 × 3 square: 42 tableaux.
sq-3 : #SYT (rect 3 3) ≡ 42
sq-3 = refl
