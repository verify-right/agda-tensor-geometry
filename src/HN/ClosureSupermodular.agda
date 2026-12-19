{-# OPTIONS --safe --without-K #-}
-- Closure operators turn a modular valuation into a supermodular one.
--
-- Let V be a valuation on a lattice L (monotone and modular: val (x∨y) + val (x∧y) = val x + val y) and c a monotone,
-- extensive closure operator.  On c-fixed elements put the join x ∨ᶜ y = c (x ∨ y); the meet is the lattice meet.
--   `∨ᶜ-upper`, `∨ᶜ-least`   ∨ᶜ is the least c-fixed upper bound of two fixed elements;
--   `defect`                 val (x ∨ᶜ y) + val (x ∧ y) = val x + val y + δ,   δ = val (c (x ∨ y)) ∸ val (x ∨ y);
--   `supermodular`           val x + val y ≤ val (x ∨ᶜ y) + val (x ∧ y).
-- The defect is the rank gained by closing the join (the saturation length for saturation of Kisin modules).
-- When c is meet-closed on fixed elements (`MeetClosed`), x ∧ y is again fixed, so (fixed elements, ∨ᶜ, ∧) carries
-- the supermodular valuation `val`; this is the derivation of the supermodularity hypothesis of
-- `HN.ConvexSlope` for Kisin modules (Levin–Wang-Erickson, §2) from modularity of the ambient lattice.
-- Modularity of the valuation cannot be dropped: `HN.NestedSupermodular` records the failure in M₃ for nested defects.
open import Relation.Binary.Lattice.Bundles using (Lattice)
module HN.ClosureSupermodular {c₀ ℓ₁ ℓ₂} (L : Lattice c₀ ℓ₁ ℓ₂) where

open Lattice L renaming (Carrier to A)
open import Data.Nat.Base using (ℕ; _+_; _∸_) renaming (_≤_ to _≤ₙ_)
import Data.Nat.Properties as NP
open import Relation.Binary.PropositionalEquality as PE using (_≡_)
open import Lattice.Valued L using (Valuation; module Valuation; val-cong)

module _ (V : Valuation) (c : A → A)
         (c-mono : ∀ {x y} → x ≤ y → c x ≤ c y) (c-ext : ∀ x → x ≤ c x) where
  open Valuation V

  Fixed : A → Set _
  Fixed x = c x ≈ x

  MeetClosed : Set _
  MeetClosed = ∀ {x y} → Fixed x → Fixed y → Fixed (x ∧ y)

  _∨ᶜ_ : A → A → A
  x ∨ᶜ y = c (x ∨ y)

  ∨ᶜ-upperˡ : ∀ x y → x ≤ x ∨ᶜ y
  ∨ᶜ-upperˡ x y = trans (x≤x∨y x y) (c-ext _)

  ∨ᶜ-upperʳ : ∀ x y → y ≤ x ∨ᶜ y
  ∨ᶜ-upperʳ x y = trans (y≤x∨y x y) (c-ext _)

  ∨ᶜ-least : ∀ {x y z} → Fixed z → x ≤ z → y ≤ z → x ∨ᶜ y ≤ z
  ∨ᶜ-least fz xz yz = trans (c-mono (∨-least xz yz)) (reflexive fz)

  -- exact defect
  defect : ∀ x y → val x + val y + (val (x ∨ᶜ y) ∸ val (x ∨ y)) ≡ val (x ∨ᶜ y) + val (x ∧ y)
  defect x y = PE.trans (PE.cong (_+ δ) (PE.sym (modular x y)))
    (PE.trans (swap (val (x ∨ y)) (val (x ∧ y)) δ)
      (PE.cong (_+ val (x ∧ y)) (NP.m+[n∸m]≡n le)))
    where
    swap : ∀ a b d → (a + b) + d ≡ (a + d) + b
    swap a b d = PE.trans (NP.+-assoc a b d) (PE.trans (PE.cong (a +_) (NP.+-comm b d)) (PE.sym (NP.+-assoc a d b)))
    δ = val (x ∨ᶜ y) ∸ val (x ∨ y)
    le : val (x ∨ y) ≤ₙ val (x ∨ᶜ y)
    le = val-mono (c-ext (x ∨ y))

  supermodular : ∀ x y → val x + val y ≤ₙ val (x ∨ᶜ y) + val (x ∧ y)
  supermodular x y = NP.≤-trans (NP.m≤m+n _ _) (NP.≤-reflexive (defect x y))
