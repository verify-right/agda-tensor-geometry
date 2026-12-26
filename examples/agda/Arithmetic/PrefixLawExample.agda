{-# OPTIONS --safe --without-K #-}
-- Regression values for the complement law of `Arithmetic.PrefixLaw`, by `refl`, in the 2 × 3 and 3 × 2 rectangles.
module Arithmetic.PrefixLawExample where

open import Data.Nat.Base using (ℕ; _*_; _!)
open import Data.Vec.Base using (_∷_; [])
open import Data.Vec.Relation.Unary.All using (All; _∷_; [])
open import Data.Vec.Relation.Unary.Linked using ([-]; _∷_)
open import Data.Nat.Base using (z≤n; s≤s)
open import Data.Nat.Properties using (≤-refl)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Arithmetic.YoungDiagram
open import Arithmetic.AitkenRecursion using (Fb)
open import Arithmetic.PrefixLaw
open import Arithmetic.RectangularSYT using (rect)

-- ν = (3,1) inside 3^2; its complement is (2,0).
p31 : Partition 2
p31 = (3 ∷ 1 ∷ []) , (s≤s z≤n ∷ [-])

in31 : Inside 3 (rows p31)
in31 = ≤-refl ∷ s≤s z≤n ∷ []

compl-31 : rows (complement 3 p31) ≡ 2 ∷ 0 ∷ []
compl-31 = refl

-- ∅ ⊂ 3^2 has the rectangle as complement.
compl-empty : rows (complement 3 (rect 2 0)) ≡ rows (rect 2 3)
compl-empty = refl

-- ν = (2,1,1) inside 2^3 (a 3-row case); complement (1,1,0).
p211 : Partition 3
p211 = (2 ∷ 1 ∷ 1 ∷ []) , (s≤s z≤n ∷ ≤-refl ∷ [-])

compl-211 : rows (complement 2 p211) ≡ 1 ∷ 1 ∷ 0 ∷ []
compl-211 = refl

-- #SYT: (3,1) → 3, (2) → 1, (2,1,1) → 3, (1,1) → 1.
syt-31 : #SYT p31 ≡ 3
syt-31 = refl

syt-31ᶜ : #SYT (complement 3 p31) ≡ 1
syt-31ᶜ = refl

syt-211 : #SYT p211 ≡ 3
syt-211 = refl

syt-211ᶜ : #SYT (complement 2 p211) ≡ 1
syt-211ᶜ = refl

-- Both sides of `complement-law`, evaluated by computation.
law-31 : (size (rows (complement 3 p31)) !) * (#SYT p31 * Fb (rows p31))
       ≡ (size (rows p31) !) * (#SYT (complement 3 p31) * Fb (rows (complement 3 p31)))
law-31 = refl

law-211 : (size (rows (complement 2 p211)) !) * (#SYT p211 * Fb (rows p211))
        ≡ (size (rows p211) !) * (#SYT (complement 2 p211) * Fb (rows (complement 2 p211)))
law-211 = refl

-- The theorem gives the same equation.
law-31-thm : _
law-31-thm = complement-law 3 p31 in31
