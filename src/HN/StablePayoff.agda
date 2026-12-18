{-# OPTIONS --safe --without-K #-}
-- Semistable payoffs: the order-free part of the Jordan–Hölder setting, and restriction to intervals.
--
-- `HN.JordanHolderPayoff` needs a strict valuation and a decidable order to prove that Jordan–Hölder
-- filtrations have equal length. The structure the length proof rests on needs neither, and is collected
-- here for an arbitrary payoff E on a lattice, supermodular and ≤ 0 (semistable):
--   `Z-∨∧`             the elements of payoff zero are closed under join and meet, so two competing
--                      filtrations with the total slope generate a common refinement inside Z. Only
--                      supermodularity and semistability are used: no valuation, no decidability, and no
--                      total order. This is the join/intersection statement for competing filtrations.
--   `Interval`         for a ≤ b of payoff zero, the relative payoff on [a,b] is E itself, because E a = 0
--                      no shift is needed, and it is again supermodular and semistable (`rel-super`,
--                      `rel-semistable`). So a semistable interval restricts to a semistable interval and
--                      the whole development applies to it unchanged.
--   `step-equal`       along any chain of payoff-zero elements every step has payoff zero at both ends:
--                      successive stable factors all carry the total slope.
--   `strict-gap`       where stability bites: an intermediate x of payoff ≠ 0 splits [a,b] into a lower
--                      piece of strictly smaller payoff and an upper piece of strictly larger one,
--                      0 < E b − E x. Stability of a step is exactly the absence of such an x.
-- What does need the extra hypotheses: the length theorem itself. Its diamond and extension lemmas
-- decide whether two covers are comparable, so they use `dec`, and they measure a chain by a strict
-- valuation. Nothing in this module does.
-- Source: Chen–Jeannin, Harder–Narasimhan games, `JordanHolder/Defs.lean`; the separation of hypotheses
-- is ours, and `both-zero` is the one arithmetic fact behind all of it.
open import Relation.Binary.Lattice.Bundles using (Lattice)
module HN.StablePayoff {c ℓ₁ ℓ₂} (L : Lattice c ℓ₁ ℓ₂) where

open Lattice L renaming (Carrier to A)
open import Data.Nat.Base using (ℕ)
open import Data.Integer.Base using (ℤ; _+_; _-_; 0ℤ) renaming (_≤_ to _≤ᶻ_; _<_ to _<ᶻ_)
open import Data.Integer.Properties as ZP using ()
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Relation.Nullary using (¬_)
open import Relation.Binary.PropositionalEquality as PE using (_≡_; _≢_)

-- Two integers ≤ 0 whose sum is ≥ 0 are both 0.
both-zero : ∀ {a b : ℤ} → a ≤ᶻ 0ℤ → b ≤ᶻ 0ℤ → 0ℤ ≤ᶻ a + b → a ≡ 0ℤ × b ≡ 0ℤ
both-zero {a} {b} a≤ b≤ s = ZP.≤-antisym a≤ a≥ , ZP.≤-antisym b≤ b≥
  where
  a≥ : 0ℤ ≤ᶻ a
  a≥ = ZP.≤-trans s (PE.subst (a + b ≤ᶻ_) (ZP.+-identityʳ a) (ZP.+-monoʳ-≤ a b≤))
  b≥ : 0ℤ ≤ᶻ b
  b≥ = ZP.≤-trans s (PE.subst (a + b ≤ᶻ_) (ZP.+-identityˡ b) (ZP.+-monoˡ-≤ b a≤))

module Core (E : A → ℤ) (E-super : ∀ x y → E x + E y ≤ᶻ E (x ∨ y) + E (x ∧ y))
            (semistable : ∀ x → E x ≤ᶻ 0ℤ) where

  Zero : A → Set
  Zero x = E x ≡ 0ℤ

  -- Joins and meets of competing filtrations of the total slope stay at the total slope.
  Z-∨∧ : ∀ {x y} → Zero x → Zero y → Zero (x ∨ y) × Zero (x ∧ y)
  Z-∨∧ {x} {y} zx zy = both-zero (semistable _) (semistable _)
    (PE.subst (_≤ᶻ E (x ∨ y) + E (x ∧ y)) (PE.cong₂ _+_ zx zy) (E-super x y))

  -- Successive stable factors of a chain in Z all carry the total slope.
  step-equal : ∀ {x y} → Zero x → Zero y → E x ≡ E y
  step-equal zx zy = PE.trans zx (PE.sym zy)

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
