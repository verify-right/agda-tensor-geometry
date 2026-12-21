{-# OPTIONS --safe --without-K #-}
-- One numerical cut: widths 4 + 6 = 9 + 1 and hulls 3, 4, 5 give excesses 1 + 2 ≤ 4.
-- The same algebra accepts the inhabited one-point mask of sign 0.
module Arithmetic.CutExcessExample where

open import Data.Nat.Base using (ℕ; _+_; _≤_; z≤n; s≤s)
import Data.Nat.Properties as NP
open import Data.Fin.Base using (zero)
open import Data.Fin.Subset using (Subset; inside; Nonempty)
open import Data.Product.Base using (_,_)
open import Data.Vec.Base using (_∷_; []; here)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Arithmetic.CutMasks using (0s; meet)
open import Arithmetic.CutExcess
  _+_ _≤_ NP.≤-refl NP.≤-trans (λ {x} y≤z → NP.+-monoʳ-≤ x y≤z)
  NP.+-comm NP.+-assoc (λ {x} {y} {k} le → NP.+-cancelʳ-≤ k x y le)

six≤seven : 6 ≤ 7
six≤seven = s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))

sample : 1 + 2 ≤ 4
sample = from-widths 4 6 9 1 3 4 5 1 2 4 refl refl refl refl six≤seven

ss = 0s ∷ []
Z C : Subset 1
Z = inside ∷ []
C = inside ∷ []

zeroWidth : Subset 1 → ℕ
zeroWidth _ = 0

inhabited : Nonempty (meet ss Z C)
inhabited = zero , here

flat : 0 + 0 ≤ 0
flat = cut-excess ss Z C zeroWidth zeroWidth inhabited 0 0 0
  refl refl refl refl NP.≤-refl refl refl
