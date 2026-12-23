{-# OPTIONS --safe --without-K #-}
-- The walk from (0,0) along (2,0), (0,1) enters x ≥ 1 on its first edge, at
-- s = 1/2.
module Arithmetic.ClipEntryExample where

open import Arithmetic.ClipEntry
open import Data.Bool.Base using (Bool; true; false)
open import Data.Integer.Base using (+_)
open import Data.List.Base using ([]; _∷_)
open import Data.Product.Base using (_,_)
open import Data.Rational.Base using (ℚ; _/_; 0ℚ; _<_; _+_; _*_)
import Data.Rational.Properties as Q
open import Data.Unit.Base using (tt)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Relation.Nullary.Decidable using (toWitness)

private
  1ℚ′ 2ℚ : ℚ
  1ℚ′ = (+ 1) / 1
  2ℚ = (+ 2) / 1

entry-s : ∀ {u c p E} → Entry u c p E → ℚ
entry-s (stays-below _) = 0ℚ
entry-s (enters X) = Entering.s X

walk : Entry (1ℚ′ , 0ℚ) 1ℚ′ (0ℚ , 0ℚ) ((2ℚ , 0ℚ) ∷ (0ℚ , 1ℚ′) ∷ [])
walk = first-entry (1ℚ′ , 0ℚ) 1ℚ′ (0ℚ , 0ℚ) ((2ℚ , 0ℚ) ∷ (0ℚ , 1ℚ′) ∷ [])
        (toWitness {a? = 1ℚ′ * 0ℚ + 0ℚ * 0ℚ Q.<? 1ℚ′} tt)

half : entry-s walk ≡ (+ 1) / 2
half = refl
