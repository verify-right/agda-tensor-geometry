{-# OPTIONS --safe --without-K #-}
-- A three-point game: X = {0 < 1 < 2}, payoffs μ(0,1) = 1, μ(1,2) = 3, μ(0,2) = 2.
-- A moves first and plays x = 0 (replies give 1 or 2); B moves first and plays y = 2 (replies give 2 or 3).
-- Both values are 2, certified by response functions α, β.
module Presentation.GameExample where

open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Nat.Base using (s≤s; z≤n)
open import Data.Fin.Base using (_<_)
open import Data.Integer.Base using (ℤ; +_; -[1+_]; _+_; _-_) renaming (_≤_ to _≤ᶻ_)
open import Data.Integer.Properties using (≤-totalOrder)
open import Data.Product.Base using (_,_)
open import Data.Fin.Base using (fromℕ)
open import HN.Game

X : Set
X = Fin 3

⊥′ ⊤′ : X
⊥′ = zero
⊤′ = suc (suc zero)

μ : X → X → ℤ
μ zero (suc zero) = + 1
μ (suc zero) (suc (suc zero)) = + 3
μ zero (suc (suc zero)) = + 2
μ _ _ = + 0

open Payoff ≤-totalOrder _<_ ⊤′ ⊥′ μ

cert : Certificate (+ 2)
cert = record
  { α = λ { (suc zero) _ → zero ; (suc (suc zero)) _ → zero ; zero () ; (suc (suc (suc ()))) _ }
  ; α< = λ { (suc zero) _ → s≤s z≤n ; (suc (suc zero)) _ → s≤s z≤n ; zero () ; (suc (suc (suc ()))) _ }
  ; α≤v = λ { (suc zero) _ → Data.Integer.Base.+≤+ (s≤s z≤n) ; (suc (suc zero)) _ → Data.Integer.Base.+≤+ (s≤s (s≤s z≤n)) ; zero () ; (suc (suc (suc ()))) _ }
  ; β = λ { zero _ → suc (suc zero) ; (suc zero) _ → suc (suc zero) ; (suc (suc zero)) (s≤s (s≤s ())) }
  ; <β = λ { zero _ → s≤s z≤n ; (suc zero) _ → s≤s (s≤s z≤n) ; (suc (suc zero)) (s≤s (s≤s ())) }
  ; v≤β = λ { zero _ → Data.Integer.Base.+≤+ (s≤s (s≤s z≤n)) ; (suc zero) _ → Data.Integer.Base.+≤+ (s≤s (s≤s z≤n)) ; (suc (suc zero)) (s≤s (s≤s ())) }
  }

-- A guarantees ≤ 2 by x = 0; B guarantees ≥ 2 by y = 2
au₂ : AU (+ 2)
au₂ = zero , s≤s z≤n , λ { (suc zero) _ → Data.Integer.Base.+≤+ (s≤s z≤n) ; (suc (suc zero)) _ → Data.Integer.Base.+≤+ (s≤s (s≤s z≤n)) ; zero () ; (suc (suc (suc ()))) _ }

bl₂ : BL (+ 2)
bl₂ = suc (suc zero) , s≤s z≤n , λ { zero _ → Data.Integer.Base.+≤+ (s≤s (s≤s z≤n)) ; (suc zero) _ → Data.Integer.Base.+≤+ (s≤s (s≤s z≤n)) ; (suc (suc zero)) (s≤s (s≤s ())) ; (suc (suc (suc ()))) _ }
