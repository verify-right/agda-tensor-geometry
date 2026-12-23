{-# OPTIONS --safe --without-K #-}
-- The parity cube on the full 2×2×2 support is a difference of two non-negative tables with equal margins:
-- T⁺ = even-parity cells, T⁻ = odd-parity cells, each of total mass 4 and with all margins equal to 1.
module Algebra.TripartiteCyclesExample where

open import Data.Bool.Base using (true)
open import Data.Fin.Base using (zero; suc)
open import Data.Integer.Base using (+_)
open import Data.Product.Base using (_,_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Algebra.TripartiteMargins 2 2 2 using (M₁)
open import Algebra.TripartiteMarginsExample using (parity; parity-margins)
open import Algebra.TripartiteCycles 2 2 2 (λ _ _ _ → true)

parity-supported : Supported parity
parity-supported x y z ()

parity-difference : Difference parity
parity-difference = cycle⇒difference (parity-supported , parity-margins)

-- T⁺ has margin 1 at every (y,z).
positive-margin : M₁ (λ x y z → pos (parity x y z)) zero zero ≡ + 1
positive-margin = refl
