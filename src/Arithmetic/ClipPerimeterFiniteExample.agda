{-# OPTIONS --safe --without-K #-}
-- Example for Arithmetic.ClipPerimeterFinite.
--
-- The triangle (1,2) → (0,0) → (1,1) → (1,2) of Arithmetic.ClipPerimeterTower
-- is cut by y ≥ 1 and by y ≥ 3/2. The second cut needs the length of
-- (1,3/2), whose squared norm 13/4 is not a square in ℚ[√5][√2]. One tower,
-- built from the vectors of both cuts, contains all lengths, and both
-- clippings do not increase the perimeter.
module Arithmetic.ClipPerimeterFiniteExample where

open import Arithmetic.ClipDecomp using (Cut)
open import Arithmetic.ClipDecompExample using (n)
open import Arithmetic.ClipPerimeter using (clipped)
open import Arithmetic.ClipPerimeterFinite
open import Arithmetic.ClipPerimeterTower using (u; D; U; p₀; W; fall; rise; IsCut; getCut; X)
open import Arithmetic.ClipDecomp using (ClipCases; clip-cases)
open import Arithmetic.FiniteLengthTower using (FiniteTower)
open import Data.Integer.Base using (+_)
open import Data.List.Base using (List; []; _∷_)
open import Data.Nat.Base using (ℕ)
open import Data.Rational.Base using (ℚ; _/_)
open import Data.Product.Base using (proj₁)
open import Data.Unit.Base using (tt)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

-- y ≥ 1 (the cut of Arithmetic.ClipPerimeterTower) and y ≥ 3/2.
c₂ : ℚ
c₂ = (+ 3) / 2

cases₂ : ClipCases u c₂ p₀ D U
cases₂ = clip-cases u c₂ p₀ D U W fall rise

X₂ : Cut u c₂ p₀ D U
X₂ = getCut cases₂ tt

cuts : List (AnyCut p₀ D U)
cuts = record { cut = X } ∷ record { cut = X₂ } ∷ []

result = clip-perimeters-finite cuts

-- The radicands of the common tower.
radicands : List ℕ
radicands = FiniteTower.radicands (proj₁ result)

radicands-are : radicands ≡ 5 ∷ 13 ∷ 2 ∷ []
radicands-are = refl
