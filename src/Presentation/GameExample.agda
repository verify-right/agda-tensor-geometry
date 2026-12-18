{-# OPTIONS --safe --without-K #-}
-- A three-point game: X = {0 < 1 < 2}, payoffs μ(0,1) = 1, μ(1,2) = 3, μ(0,2) = 2.
-- A moves first and plays x = 0 (replies give 1 or 2); B moves first and plays y = 2 (replies give 2 or 3).
-- Both values are 2, certified by response functions α, β, and independently by the first-mover theorem
-- (`fm : FirstMover` below; `first-mover fm` returns a value m with AU m and BL m).
module Presentation.GameExample where

open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Nat.Base using (s≤s; z≤n)
open import Data.Fin.Base using (_<_)
open import Data.Integer.Base using (ℤ; +_; -[1+_]; _+_; _-_) renaming (_≤_ to _≤ᶻ_)
open import Data.Integer.Properties using (≤-totalOrder)
open import Data.Product.Base using (_,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality using (_≡_)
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

------------------------------------------------------------------------
-- The first-mover hypotheses hold, so `first-mover` recovers the value 2 without the certificate.

open import Data.Sum.Base using (inj₁; inj₂)
import Induction.WellFounded
open import Induction.WellFounded using (WellFounded; acc)
open import Relation.Binary.PropositionalEquality using (refl)
open import Data.Fin.Properties using () renaming (<-trans to <ᶠ-trans)

private
  R : X → X → Set
  R a b = b < a

  acc₂ : Induction.WellFounded.Acc R (suc (suc zero))
  acc₂ = acc λ { {zero} () ; {suc zero} (s≤s ()) ; {suc (suc zero)} (s≤s (s≤s ())) ; {suc (suc (suc ()))} }

  acc₁ : Induction.WellFounded.Acc R (suc zero)
  acc₁ = acc λ { {suc (suc zero)} _ → acc₂ ; {zero} () ; {suc zero} (s≤s ()) ; {suc (suc (suc ()))} }

  wf₃ : WellFounded R
  wf₃ zero = acc λ { {suc zero} _ → acc₁ ; {suc (suc zero)} _ → acc₂ ; {zero} () ; {suc (suc (suc ()))} }
  wf₃ (suc zero) = acc₁
  wf₃ (suc (suc zero)) = acc₂

fm : FirstMover
fm = record
  { wf = wf₃
  ; <-trans = <ᶠ-trans
  ; ⊥<⊤ = s≤s z≤n
  ; top = λ { zero → inj₁ (s≤s z≤n) ; (suc zero) → inj₁ (s≤s (s≤s z≤n)) ; (suc (suc zero)) → inj₂ refl }
  ; maxAt = λ { zero _ → suc (suc zero) , s≤s z≤n , λ { (suc zero) _ → Data.Integer.Base.+≤+ (s≤s z≤n) ; (suc (suc zero)) _ → Data.Integer.Base.+≤+ (s≤s (s≤s z≤n)) ; zero () ; (suc (suc (suc ()))) _ }
              ; (suc zero) _ → suc (suc zero) , s≤s (s≤s z≤n) , λ { (suc (suc zero)) _ → Data.Integer.Base.+≤+ (s≤s (s≤s (s≤s z≤n))) ; (suc zero) (s≤s ()) ; zero () ; (suc (suc (suc ()))) _ }
              ; (suc (suc zero)) (s≤s (s≤s ())) }
  ; slope = λ { zero zero () _ ; (suc y) zero () _ ; zero (suc zero) _ _ → inj₁ (Data.Integer.Base.+≤+ (s≤s z≤n)) ; (suc y) (suc zero) (s≤s ()) _ ; y (suc (suc z)) _ (s≤s (s≤s ())) }
  ; minTop = zero , s≤s z≤n , λ { zero _ → Data.Integer.Base.+≤+ (s≤s (s≤s z≤n)) ; (suc zero) _ → Data.Integer.Base.+≤+ (s≤s (s≤s z≤n)) ; (suc (suc zero)) (s≤s (s≤s ())) }
  }

value : _
value = first-mover fm


-- The first-mover recursion is an executable algorithm: it computes the value and A's optimal first move.
value-is-2 : proj₁ (first-mover fm) ≡ + 2
value-is-2 = refl

first-move-is-0 : proj₁ (proj₁ (proj₂ (first-mover fm))) ≡ zero
first-move-is-0 = refl
