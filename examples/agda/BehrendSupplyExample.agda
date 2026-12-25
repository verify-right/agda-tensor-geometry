{-# OPTIONS --safe --without-K #-}
-- Behrend supply for digits {0,1} (h = 1), base 4, two digits: the sphere class chosen by the
-- pigeonhole principle has two values and is progression-free; values lie below 4² = 16.
-- Also: the cleared theorem for k = 1, s = 4 (N = 2^16): |L|^1 ≥ N^0.
module BehrendSupplyExample where

open import Data.Nat.Base using (ℕ; _+_; _*_; _^_)
open import Data.List.Base using (List; []; _∷_; length)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
import Combinatorics.BehrendSupply as BS
open import Combinatorics.BehrendCleared

module S1 = BS 1
module Sup = S1.Supply (S1.supply 2)

set-2 : List ℕ
set-2 = Sup.set

len-2 : length set-2 ≡ 2
len-2 = refl

values-2 : set-2 ≡ 4 ∷ 1 ∷ []
values-2 = refl

-- Cleared instance k = 1, s = 4: an AP-free subset of [0, 2^16) (not evaluated).
cleared-1 : _
cleared-1 = behrend-cleared 0 0
