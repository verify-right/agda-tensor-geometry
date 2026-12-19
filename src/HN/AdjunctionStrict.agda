{-# OPTIONS --safe --without-K #-}
-- Equality cases of valuation inequalities on a strictly valued lattice.
--
-- For a strict valuation (`Lattice.Valued.Strict`) a comparable pair with equal rank is equivalent:
--     `join-strict`:  val (y ∨ b) = val y  ⇒  b ≤ y,      `≤⇒join-eq`: the converse holds without strictness;
--     `meet-strict`:  val (y ∧ b) = val y  ⇒  y ≤ b,      `≤⇒meet-eq`;
--     `unit-strict`:  for a closure operator c (y ≤ c y), val (c y) = val y ⇒ c y ≈ y;
--     `counit-strict`: for an interior operator c (c y ≤ y), val (c y) = val y ⇒ c y ≈ y.
-- So the zero set of the unit and counit defects of `HN.AdjunctionDefect` is exactly the set of fixed points
-- (reflective part of the connection), not merely a set where the defect is invisible to the rank.
-- Without strictness only the easy directions hold.
open import Relation.Binary.Lattice.Bundles using (Lattice)
module HN.AdjunctionStrict {c ℓ₁ ℓ₂} (L : Lattice c ℓ₁ ℓ₂) where

open Lattice L renaming (Carrier to A)
open import Data.Nat.Base using (ℕ)
open import Relation.Binary.PropositionalEquality as PE using (_≡_)
open import Lattice.Valued L using (Valuation; Strict; module Valuation; val-cong)

module _ (V : Valuation) where
  open Valuation V

  ≤⇒join-eq : ∀ {y b} → b ≤ y → val (y ∨ b) ≡ val y
  ≤⇒join-eq h = val-cong V (antisym (∨-least (reflexive Eq.refl) h) (x≤x∨y _ _))

  ≤⇒meet-eq : ∀ {y b} → y ≤ b → val (y ∧ b) ≡ val y
  ≤⇒meet-eq h = val-cong V (antisym (x∧y≤x _ _) (∧-greatest (reflexive Eq.refl) h))

  module _ (strict : Strict V) where
    join-strict : ∀ {y b} → val (y ∨ b) ≡ val y → b ≤ y
    join-strict {y} {b} e = trans (y≤x∨y y b) (reflexive (Eq.sym (strict (x≤x∨y y b) (PE.sym e))))

    meet-strict : ∀ {y b} → val (y ∧ b) ≡ val y → y ≤ b
    meet-strict {y} {b} e = trans (reflexive (Eq.sym (strict (x∧y≤x y b) e))) (x∧y≤y y b)

    unit-strict : ∀ (cl : A → A) → (∀ y → y ≤ cl y) → ∀ y → val (cl y) ≡ val y → cl y ≈ y
    unit-strict cl up y e = Eq.sym (strict (up y) (PE.sym e))

    counit-strict : ∀ (cl : A → A) → (∀ y → cl y ≤ y) → ∀ y → val (cl y) ≡ val y → cl y ≈ y
    counit-strict cl dn y e = strict (dn y) e
