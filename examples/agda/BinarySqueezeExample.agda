{-# OPTIONS --safe --without-K #-}
-- Squeeze for q = 3, m = 10: 2^15 ≤ 3^10 < 2^16, hence 15·d ≤ 10·F⟨3⟩ ≤ 16·d.
-- The model T = ℕ with ≲ = ≤, ⟨n⟩ = n, ⊗ = · has the diagonal laws; prices are ℕ-valued.
module BinarySqueezeExample where

open import Data.Nat.Base using (ℕ; _≤_; _<_; _*_; _^_)
open import Data.Nat.Properties
open import Data.Product.Base using (_×_; _,_)
open import Relation.Nullary.Decidable using (from-yes)
open import Arithmetic.BinarySqueeze

open Tensors _≤_ ≤-refl ≤-trans (λ n → n) _*_ (λ m≤n → m≤n) (λ m n → ≤-refl) (λ m n → ≤-refl) *-mono-≤

lo : 2 ^ 15 ≤ 3 ^ 10
lo = from-yes (2 ^ 15 ≤? 3 ^ 10)

hi : 3 ^ 10 < 2 ^ 16
hi = from-yes (3 ^ 10 <? 2 ^ 16)

squeeze-3-10 : (2 ^ 15 ≤ (3 ⊗^ 10)) × ((3 ⊗^ 10) ≤ 2 ^ 16)
squeeze-3-10 = squeeze 3 10 15 lo hi

floor-3-10 : Floor 59048 15
floor-3-10 = lo , hi
