{-# OPTIONS --safe --without-K #-}
-- h = 2, n = 2: digits (b, r) with r < 3, base 6, 36 points, colours (leading bits, ‖r‖²).
-- The colour class of bits (0,0) and ‖r‖² = 1 is {(1,0), (0,1)} with values 1 and 6.
module Combinatorics.StrongAPFreeExample where

open import Data.Bool.Base using (true; false)
open import Data.Fin.Base using (Fin) renaming (zero to fz; suc to fs)
open import Data.List.Base using (length)
open import Data.Nat.Base using (ℕ; _≤_; _*_; _^_)
open import Data.Nat.Properties using (≤-refl)
open import Data.Product.Base using (_,_; _×_; ∃; proj₁)
open import Data.Unit.Base using (tt)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Combinatorics.CarryFree 2
open import Combinatorics.StrongAPFree 2 2

-- digits (false,1),(false,0) read least significant first: value 1; (false,0),(false,1): value 6.
p₁ p₂ : Pts 2
p₁ = (false , fs fz) , (false , fz) , tt
p₂ = (false , fz) , (false , fs fz) , tt

values : (val p₁ ≡ 1) × (val p₂ ≡ 6)
values = refl , refl

same-colour : colour p₁ ≡ colour p₂
same-colour = refl

class-size : count (colour p₁) (pts 2) ≡ 2
class-size = refl

pts-size : length (pts 2) ≡ 36
pts-size = refl

-- The theorem `large-class` at these parameters.
large : ∃ λ k → 36 ≤ (4 * 9) * count k (pts 2)
large = large-class
