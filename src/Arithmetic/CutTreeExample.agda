{-# OPTIONS --safe --without-K #-}
-- The A.9 cut tree of five points of ℚ².
--
-- Sites 0..4 are (0,0), (2,0), (2,2), (0,2), (1,1). The line through
-- (0,0) and (2,2) carries sites 0, 2, 4; site 3 is strictly above it and
-- site 1 strictly below. The seam extremes are sites 0 and 2, so
-- Y⁺ = {0, 2, 3} and Y⁻ = {0, 1, 2}, each of size 3 < 5. The tree is
-- computed by `build` and checked by `refl`.
module Arithmetic.CutTreeExample where

open import Arithmetic.CutMasks using (⊕; 0s; ⊖)
open import Arithmetic.CutTree {5}
open import Arithmetic.CutTreeMeasure using (online; open⁺; open⁻)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Fin.Subset using (Subset; ⁅_⁆; _∪_; inside; outside; ∣_∣)
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.Nat.Base using (s≤s; z≤n)
open import Data.Vec.Base using (Vec; []; _∷_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

private
  full : Subset 5
  full = inside ∷ inside ∷ inside ∷ inside ∷ inside ∷ []

  signs : _
  signs = 0s ∷ ⊖ ∷ 0s ∷ ⊕ ∷ 0s ∷ []

  site0 site2 : Fin 5
  site0 = zero
  site2 = suc (suc zero)

  theCut : Cut full
  theCut = record
    { ss = signs ; E = ⁅ site0 ⁆ ∪ ⁅ site2 ⁆
    ; E≤2 = s≤s (s≤s z≤n)
    ; line≥2 = s≤s (s≤s z≤n) ; side⁺≥1 = s≤s z≤n ; side⁻≥1 = s≤s z≤n }

  choose : ∀ Z → Maybe (Cut Z)
  choose (inside ∷ inside ∷ inside ∷ inside ∷ inside ∷ []) = just theCut
  choose _ = nothing

  Y⁺-mask Y⁻-mask : Subset 5
  Y⁺-mask = inside ∷ outside ∷ inside ∷ inside ∷ outside ∷ []
  Y⁻-mask = inside ∷ inside ∷ inside ∷ outside ∷ outside ∷ []

-- The tree: one cut, two leaves.
example : build choose full ≡ node theCut (leaf Y⁺-mask) (leaf Y⁻-mask)
example = refl
