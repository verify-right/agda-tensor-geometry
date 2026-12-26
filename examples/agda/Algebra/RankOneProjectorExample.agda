{-# OPTIONS --safe --without-K #-}

-- Regression example for Algebra.RankOneProjector: the module ℤ over itself
-- with ⟨x,y⟩ = x·y.  Here κ_v(x) = v²x and κ_v² = v² κ_v.

module Algebra.RankOneProjectorExample where

open import Data.Integer using (ℤ; +_; -[1+_])
open import Data.Integer.Properties using (+-*-commutativeRing; *-comm; *-assoc; *-distribˡ-+; ≡-setoid)
open import Algebra.Module.Construct.TensorUnit using (⟨module⟩)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong; sym; trans)
open import Algebra.RankOneProjector (⟨module⟩ {R = +-*-commutativeRing})
open import Algebra.Bundles using (CommutativeRing)
open import Data.Integer.Base using (_*_; _+_)

form : SymmetricForm
form = record
  { ⟨_,_⟩ = _*_
  ; cong₂ = λ {x} eq → cong (x *_) eq
  ; symmetric = *-comm
  ; add₂ = *-distribˡ-+
  ; scale₂ = λ x s y → trans (sym (*-assoc x s y)) (trans (cong (_* y) (*-comm x s)) (*-assoc s x y))
  }

-- κ_3 ∘ κ_3 = 9 κ_3, from the generic law with ⟨3,3⟩ = 9.
κ3-square : ∀ x → κ form (+ 3) (κ form (+ 3) x) ≡ (+ 9) * κ form (+ 3) x
κ3-square = κ-square-norm form {v = + 3} refl

-- concrete evaluation
κ-value : κ form (+ 3) (+ 2) ≡ + 18
κ-value = refl

κ-compose-value : κ form (+ 2) (κ form (+ 3) (+ 1)) ≡ + 36
κ-compose-value = refl
