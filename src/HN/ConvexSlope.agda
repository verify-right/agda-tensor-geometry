{-# OPTIONS --safe --without-K #-}
-- Slopes of a supermodular degree are convex payoffs (Chen–Jeannin, `PayoffFunction/Convex.lean`).
--
-- Convexity of a payoff μ on a lattice: μ(x∧y, x) ≤ μ(y, x∨y) whenever x ≰ y. For the slope
-- μ(a,c) = (D c − D a)/(ρ c − ρ a) of a supermodular degree D on a modular ℕ-valued lattice, the two
-- intervals [x∧y, x] and [y, x∨y] have the same rank r = ρx − ρ(x∧y) = ρ(x∨y) − ρy (`rank-transport`)
-- and the numerators compare by D x + D y ≤ D(x∧y) + D(x∨y) (`degree-transport`). Hence the slopes
-- are comparable with a common denominator: (D x − D(x∧y))/r ≤ (D(x∨y) − D y)/r.
open import Relation.Binary.Lattice.Bundles using (Lattice)
module HN.ConvexSlope {c ℓ₁ ℓ₂} (L : Lattice c ℓ₁ ℓ₂) where

open Lattice L renaming (Carrier to A)
open import Data.Nat.Base using (_+_) renaming (_≤_ to _≤ₙ_)
open import Data.Integer.Base using (ℤ; +_; _-_; 0ℤ) renaming (_≤_ to _≤ᶻ_; _+_ to _+ᶻ_)
open import Data.Integer.Properties using (0≤i-j⇒j≤i; i≤j⇒0≤j-i)
open import Data.Integer.Tactic.RingSolver using (solve-∀)
open import Relation.Binary.PropositionalEquality as PE using (_≡_)
open import Lattice.Valued L using (Valuation; module Valuation)

module Core (V : Valuation) where
  open Valuation V

  ρ : A → ℤ
  ρ x = + val x

  -- modular law in ℤ: ρ(x∨y) + ρ(x∧y) = ρx + ρy
  ρ-modular : ∀ x y → ρ (x ∨ y) +ᶻ ρ (x ∧ y) ≡ ρ x +ᶻ ρ y
  ρ-modular x y = PE.trans (PE.sym (Data.Integer.Properties.pos-+ (val (x ∨ y)) (val (x ∧ y))))
    (PE.trans (PE.cong +_ (modular x y)) (Data.Integer.Properties.pos-+ (val x) (val y)))

  private
    lem : ∀ a b j m → j +ᶻ m ≡ a +ᶻ b → a - m ≡ j - b
    lem a b j m e = PE.trans (r₁ a b m) (PE.trans (PE.cong (λ t → (t - m) - b) (PE.sym e)) (r₂ j m b))
      where r₁ : ∀ a b m → a - m ≡ ((a +ᶻ b) - m) - b
            r₁ = solve-∀
            r₂ : ∀ j m b → ((j +ᶻ m) - m) - b ≡ j - b
            r₂ = solve-∀

  rank-transport : ∀ x y → ρ x - ρ (x ∧ y) ≡ ρ (x ∨ y) - ρ y
  rank-transport x y = lem (ρ x) (ρ y) (ρ (x ∨ y)) (ρ (x ∧ y)) (ρ-modular x y)

  -- supermodular degree: the numerator over [x∧y, x] is at most the numerator over [y, x∨y]
  module _ (D : A → ℤ) (D-super : ∀ x y → D x +ᶻ D y ≤ᶻ D (x ∧ y) +ᶻ D (x ∨ y)) where
    degree-transport : ∀ x y → D x - D (x ∧ y) ≤ᶻ D (x ∨ y) - D y
    degree-transport x y = 0≤i-j⇒j≤i (PE.subst (0ℤ ≤ᶻ_) (r (D x) (D y) (D (x ∧ y)) (D (x ∨ y))) (i≤j⇒0≤j-i (D-super x y)))
      where r : ∀ dx dy dm dj → (dm +ᶻ dj) - (dx +ᶻ dy) ≡ (dj - dy) - (dx - dm)
            r = solve-∀
