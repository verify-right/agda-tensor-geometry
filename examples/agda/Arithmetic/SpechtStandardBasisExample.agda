{-# OPTIONS --safe --without-K #-}
-- Example for Arithmetic.StandardTableauList and Arithmetic.SpechtStandardBasis, shapes (2,2) and (2,3).
--
-- [03|12] is the tableau with columns (0,3) and (1,2).
--   * The enumeration of the 16 words of length 4 finds the standard tableaux [02|13] and [01|23], in this order
--     (`tableaux-22`); their words are 0011 and 0101. For (2,3) it finds five tableaux (`number-23`).
--   * In the basis b₀ = v[02|13], b₁ = v[01|23] the polytabloid v[03|12] has the coordinates 1, −1 (`coordinates-22`).
--     They are computed from its values at the two pivot words 0011 and 0101 only, and agree with the straightening
--     v[03|12] = − v[01|23] + v[02|13] of `Arithmetic.SpechtStraighteningExample`.
module Arithmetic.SpechtStandardBasisExample where

open import Data.Fin.Base using (toℕ)
open import Data.List.Base using ([]; _∷_; map; tabulate; length)
open import Data.Integer.Base using (+_; -[1+_])
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

open import Tensor.WordBasis using (Perm)
open import Arithmetic.SpechtVector using (v)
open import Arithmetic.SpechtStandard using (tab)
open import Arithmetic.StandardTableauList using (standardTableaux; module Standard)
open import Arithmetic.SpechtStraighteningExample using (t22)

tableaux-22 : map (λ t → tabulate (λ b → toℕ (Perm.π (tab t) b))) (standardTableaux 2 2) ≡
  (0 ∷ 2 ∷ 1 ∷ 3 ∷ []) ∷ (0 ∷ 1 ∷ 2 ∷ 3 ∷ []) ∷ []
tableaux-22 = refl

number-23 : length (standardTableaux 2 3) ≡ 5
number-23 = refl

coordinates-22 : tabulate (Standard.coordinates 2 2 (v 2 2 t22)) ≡ + 1 ∷ -[1+ 0 ] ∷ []
coordinates-22 = refl
