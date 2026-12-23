{-# OPTIONS --safe --without-K #-}
-- (2,1,1): m = 4, multinomial = 12, ∏ mᵢ^mᵢ = 4, N = 3: 4⁴ = 256 ≤ 5³·12·4 = 6000 (and 12·4 = 48 ≤ 256).
-- Edge cases: the empty list and all-zero counts (m = 0) are instances of the same theorem.
module Arithmetic.TypeCountingLowerExample where

open import Data.Nat.Base
import Data.List.Base
open import Data.List.Base using (_∷_; [])
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Arithmetic.Multinomial
open import Arithmetic.TypeCounting using (product-powers)
open import Arithmetic.TypeCountingLower

ms : Data.List.Base.List ℕ
ms = 2 ∷ 1 ∷ 1 ∷ []

_ : multinomial ms * product-powers ms ≡ 48
_ = refl

lower : sum ms ^ sum ms ≤ suc (sum ms) ^ 3 * (multinomial ms * product-powers ms)
lower = lower-bound ms

zeros : 0 ^ 0 ≤ suc 0 ^ 2 * (multinomial (0 ∷ 0 ∷ []) * product-powers (0 ∷ 0 ∷ []))
zeros = lower-bound (0 ∷ 0 ∷ [])
