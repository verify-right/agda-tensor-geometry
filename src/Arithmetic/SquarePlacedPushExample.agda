{-# OPTIONS --safe --without-K #-}
-- `end4` and `front4` at the constant price 0 over ℕ and ℚ-tensors: both are 0 ≤ 0.
module Arithmetic.SquarePlacedPushExample where

open import Data.Fin.Base using (Fin; zero; suc)
open import Data.List.Base using (List; length; _∷_; [])
open import Data.Nat.Base using (ℕ; _≤_; z≤n)
open import Data.Nat.Properties using (≤-refl; ≤-trans)
open import Data.Product.Base using (_,_)
open import Data.Rational.Base using (1ℚ)
open import Data.Rational.Properties using (+-*-commutativeRing; 1≢0)
open import Data.Unit.Base using (tt)
open import Algebra.Bundles using (CommutativeRing)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Arithmetic.SquareStarOrder (CommutativeRing.commutativeSemiring +-*-commutativeRing)
  using (Site)
open Site
open import Arithmetic.SquarePriceTransport (CommutativeRing.commutativeSemiring +-*-commutativeRing)
  using (splice; module Placed)
open import Tensor.Finite (CommutativeRing.commutativeSemiring +-*-commutativeRing) using (Tensor; Index)
open import Arithmetic.StarRestriction (CommutativeRing.commutativeSemiring +-*-commutativeRing) using (extend)
open import Arithmetic.SquarePlacedPush (CommutativeRing.commutativeSemiring +-*-commutativeRing)
  using (module Prices)

F : ∀ {ds} → (Fin (length ds) → Site) → Tensor ds → ℕ
F _ _ = 0

y4 : Fin 4 → Site
y4 _ = a

open import Arithmetic.SquareSitePlacement (CommutativeRing.commutativeSemiring +-*-commutativeRing)
  using (module Placement)
open Placement y4 O using (last5; first5)

open Prices _≤_ ≤-refl ≤-trans F y4 O using (end4; front4)

T : Tensor (1 ∷ 1 ∷ 1 ∷ 1 ∷ [])
T _ = 1ℚ

idx : Index (1 ∷ 1 ∷ 1 ∷ 1 ∷ [])
idx = zero , zero , zero , zero , tt

adj : Placed.End4 _≤_ ≤-refl ≤-trans F
adj = record { at-end-4 = λ _ _ _ _ → z≤n }

push : Placed.Adjoin (λ x y → y ≤ x) ≤-refl (λ xy yz → ≤-trans yz xy) F
push = record { splice-price = λ _ _ _ _ _ _ → z≤n }

end : F last5 (splice (1 ∷ 1 ∷ 1 ∷ 1 ∷ []) [] T) ≤ F y4 T
end = end4 (λ _ _ → z≤n) adj T idx 1≢0

front : F y4 T ≤ F first5 (extend T)
front = front4 push T idx 1≢0
