{-# OPTIONS --safe --without-K #-}
-- `Arithmetic.SquareUpperPlaced` over ℕ with the maximum, the constant price 0 and W = 0.
-- It tests that the fields fit together; the price is not the price of the paper.
module Arithmetic.SquareUpperPlacedExample where

open import Data.Nat.Base using (ℕ; _⊔_; _≤_; s≤s; z≤n)
open import Data.Nat.Properties using (+-*-commutativeSemiring; ⊔-0-commutativeMonoid; ≤-refl; ≤-trans; ⊔-idem; ≤-reflexive)
open import Data.List.Base using (_∷_; [])
open import Data.Fin.Base using (Fin)
open import Tensor.Finite +-*-commutativeSemiring using (Tensor)
open import Tensor.Zero +-*-commutativeSemiring using (IsZero)
open import Relation.Nullary using (¬_)
import Arithmetic.SquareUpperPlaced +-*-commutativeSemiring (λ ()) ⊔-0-commutativeMonoid _≤_
  ≤-refl ≤-trans (λ {x} {y} {u} {v} p r → Data.Nat.Properties.⊔-mono-≤ p r) as Upper

open Upper.Prices (λ _ → 0) (λ _ _ → ≤-refl) (λ _ _ → ≤-refl)
  (λ _ _ _ _ _ _ → z≤n) (λ _ → 0)
open At 2 using (upper)

-- A nonzero tensor on four 2-legs has price at most W 2 = 0.
bound : (T : Tensor (2 ∷ 2 ∷ 2 ∷ 2 ∷ [])) → ¬ IsZero T → 0 ≤ 0
bound T nz = upper (s≤s z≤n) z≤n T nz
