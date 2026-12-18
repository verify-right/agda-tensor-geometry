{-# OPTIONS --safe --without-K #-}
-- Restriction of a semistable integer payoff to an interval, and the gap at an unstable point.
--
-- For a ≤ b of payoff zero (`HN.StablePayoff`), the relative payoff on [a,b] is E itself, because E a = 0
-- and no shift is needed; it is again supermodular and semistable (`rel-super`, `rel-semistable`). So a
-- semistable interval restricts to a semistable interval and the whole development applies to it unchanged.
-- `strict-gap`: an intermediate x of payoff ≠ 0 satisfies 0 < E b − E x, so stability of a step is exactly
-- the absence of such an x. These use subtraction, so the payoff is ℤ-valued here; the order-free core,
-- valid in any partially ordered monoid, is `HN.StablePayoff`.
open import Relation.Binary.Lattice.Bundles using (Lattice)
module HN.StableInterval {c ℓ₁ ℓ₂} (L : Lattice c ℓ₁ ℓ₂) where

open Lattice L renaming (Carrier to A)
open import Data.Integer.Base using (ℤ; _+_; _-_; 0ℤ) renaming (_≤_ to _≤ᶻ_; _<_ to _<ᶻ_)
import Data.Integer.Properties as ZP
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Relation.Nullary using (¬_)
open import Relation.Binary.PropositionalEquality as PE using (_≡_)

module Core (E : A → ℤ) (E-super : ∀ x y → E x + E y ≤ᶻ E (x ∨ y) + E (x ∧ y))
            (semistable : ∀ x → E x ≤ᶻ 0ℤ) where

  Zero : A → Set
  Zero x = E x ≡ 0ℤ

  -- Restriction to an interval whose ends have payoff zero.
  module Interval (a b : A) (a≤b : a ≤ b) (za : Zero a) (zb : Zero b) where

    In : A → Set _
    In x = (a ≤ x) × (x ≤ b)

    In-∨ : ∀ {x y} → In x → In y → In (x ∨ y)
    In-∨ (ax , xb) (ay , yb) = trans ax (x≤x∨y _ _) , ∨-least xb yb

    In-∧ : ∀ {x y} → In x → In y → In (x ∧ y)
    In-∧ (ax , xb) (ay , yb) = ∧-greatest ax ay , trans (x∧y≤x _ _) xb

    -- The relative payoff on [a,b] is E itself: E a = 0, so no shift is needed.
    rel : A → ℤ
    rel x = E x - E a

    rel-is-E : ∀ x → rel x ≡ E x
    rel-is-E x = PE.trans (PE.cong (λ t → E x - t) za) (ZP.+-identityʳ (E x))

    rel-semistable : ∀ x → rel x ≤ᶻ 0ℤ
    rel-semistable x = PE.subst (_≤ᶻ 0ℤ) (PE.sym (rel-is-E x)) (semistable x)

    rel-super : ∀ x y → rel x + rel y ≤ᶻ rel (x ∨ y) + rel (x ∧ y)
    rel-super x y = PE.subst₂ _≤ᶻ_ (PE.sym (PE.cong₂ _+_ (rel-is-E x) (rel-is-E y)))
                                   (PE.sym (PE.cong₂ _+_ (rel-is-E (x ∨ y)) (rel-is-E (x ∧ y))))
                                   (E-super x y)

    ends : Zero a × Zero b
    ends = za , zb

    -- Stability: an intermediate point of nonzero payoff strictly separates the two pieces.
    strict-gap : ∀ x → ¬ Zero x → 0ℤ <ᶻ E b - E x
    strict-gap x nz = PE.subst (0ℤ <ᶻ_) shape (ZP.neg-mono-< (ZP.≤∧≢⇒< (semistable x) nz))
      where
      open import Data.Integer.Base using (-_)
      shape : - E x ≡ E b - E x
      shape = PE.trans (PE.sym (ZP.+-identityˡ (- E x))) (PE.cong (λ t → t - E x) (PE.sym zb))
