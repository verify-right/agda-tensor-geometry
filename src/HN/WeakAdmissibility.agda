{-# OPTIONS --safe --without-K #-}
-- Weak admissibility as degree-zero semistability.
--
-- Take two degree functions tH (Hodge) and tN (Newton) on a valued lattice and set D = tH − tN. An interval
-- [a,b] is weakly admissible when tH x − tH a ≤ tN x − tN a for every x in it, with equality at x = b
-- (the Hodge slope of each subobject is at most its Newton slope, with equality in total). Our
-- maximal-slope convention reads this as: D has maximal slope 0 on [a,b] (`Max a b 0 1`) and total degree 0.
--     `weakly-admissible⇒` and `weakly-admissible⇐`: the condition is exactly `Max a b 0 1` together with
--                   D b − D a = 0, so weak admissibility is HN semistability of D at slope 0 and everything
--                   proved for semistable intervals (`HN.Series`, `HN.Stability`) applies to it.
-- Twisting tH by n·rank translates the slope by `HN.TateTwist`; instantiating this module at the twisted
-- degrees is not done here.
-- Scope. This is the finite lattice shadow of the definition for filtered φ-modules (Hartl, Pink); it
-- treats tH, tN as given degrees and says nothing about how they arise from a filtration or a φ-structure.
-- Supermodularity of D (`D-super`) holds when tH and tN are modular.
open import Relation.Binary.Lattice.Bundles using (Lattice)
module HN.WeakAdmissibility {c ℓ₁ ℓ₂} (L : Lattice c ℓ₁ ℓ₂) where

open Lattice L renaming (Carrier to A)
open import Level using (_⊔_)
open import Data.Nat.Base using (ℕ)
open import Data.Integer.Base using (ℤ; +_; _+_; _-_; _*_; 0ℤ) renaming (_≤_ to _≤ᶻ_)
import Data.Integer.Properties as ZP
open import Data.Integer.Tactic.RingSolver using (solve-∀)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality as PE using (_≡_)
open import Lattice.Valued L using (Valuation; Strict; module Valuation)
import HN.Slope L as S

module Core (V : Valuation) (strict : Strict V)
            (tH tN : A → ℤ)
            (D-cong : ∀ {x y} → x ≈ y → tH x - tN x ≡ tH y - tN y)
            (D-super : ∀ x y → (tH x - tN x) + (tH y - tN y) ≤ᶻ (tH (x ∧ y) - tN (x ∧ y)) + (tH (x ∨ y) - tN (x ∨ y))) where
  open Valuation V

  D : A → ℤ
  D x = tH x - tN x

  module S₀ = S.Core V strict D D-cong D-super

  -- Hodge slope ≤ Newton slope on every subobject, with equality in total.
  WeaklyAdmissible : A → A → Set (c ⊔ ℓ₂)
  WeaklyAdmissible a b = (∀ x → a ≤ x → x ≤ b → tH x - tH a ≤ᶻ tN x - tN a) × (tH b - tH a ≡ tN b - tN a)

  private
    G≡ : ∀ hx ha nx na r s → (+ 1) * ((hx - nx) - (ha - na)) - 0ℤ * (r - s) ≡ (hx - ha) - (nx - na)
    G≡ = solve-∀

  G-at-zero : ∀ a x → S₀.G a 0ℤ 1 x ≡ (tH x - tH a) - (tN x - tN a)
  G-at-zero a x = G≡ (tH x) (tH a) (tN x) (tN a) (S₀.ρ x) (S₀.ρ a)

  private
    dd : ∀ hb ha nb na → (hb - nb) - (ha - na) ≡ (hb - ha) - (nb - na)
    dd = solve-∀

  total-degree : ∀ a b → (tH b - tH a ≡ tN b - tN a) → D b - D a ≡ 0ℤ
  total-degree a b eq = PE.trans (dd (tH b) (tH a) (tN b) (tN a))
    (PE.trans (PE.cong (λ t → t - (tN b - tN a)) eq) (ZP.+-inverseʳ (tN b - tN a)))

  total-degree⁻¹ : ∀ a b → D b - D a ≡ 0ℤ → tH b - tH a ≡ tN b - tN a
  total-degree⁻¹ a b z = ZP.i-j≡0⇒i≡j (tH b - tH a) (tN b - tN a) (PE.trans (PE.sym (dd (tH b) (tH a) (tN b) (tN a))) z)

  weakly-admissible⇒ : ∀ {a b} → WeaklyAdmissible a b → S₀.Max a b 0ℤ 1 × (D b - D a ≡ 0ℤ)
  weakly-admissible⇒ {a} {b} (le , eq) = max , total-degree a b eq
    where
    max : S₀.Max a b 0ℤ 1
    max x a≤x x≤b = PE.subst (_≤ᶻ 0ℤ) (PE.sym (G-at-zero a x)) (ZP.i≤j⇒i-j≤0 (le x a≤x x≤b))

  weakly-admissible⇐ : ∀ {a b} → S₀.Max a b 0ℤ 1 × (D b - D a ≡ 0ℤ) → WeaklyAdmissible a b
  weakly-admissible⇐ {a} {b} (max , z) = le , total-degree⁻¹ a b z
    where
    le : ∀ x → a ≤ x → x ≤ b → tH x - tH a ≤ᶻ tN x - tN a
    le x a≤x x≤b = ZP.i-j≤0⇒i≤j (PE.subst (_≤ᶻ 0ℤ) (G-at-zero a x) (max x a≤x x≤b))
