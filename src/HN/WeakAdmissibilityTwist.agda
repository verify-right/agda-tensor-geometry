{-# OPTIONS --safe --without-K #-}
-- A twist of the Hodge degree moves the weakly admissible slope from 0 to −n.
--
-- Replace tH by tH′ x = tH x + n·ρ x (ρ = rank). Then [a,b] is weakly admissible for (tH′, tN) iff, for
-- D = tH − tN, D has maximal slope −n on [a,b] and total degree D b − D a = −n · (ρ b − ρ a). This is
-- `HN.WeakAdmissibility` composed with `HN.TateTwist.twist-max`: the twisted pair's degree is
-- D′ = D + n ρ pointwise, the slope defect G depends on D only through its values (`G-pointwise`), and the
-- slope 0 for D′ is the slope −n for D. Finite lattice statement; no φ-module structure.
open import Relation.Binary.Lattice.Bundles using (Lattice)
module HN.WeakAdmissibilityTwist {c ℓ₁ ℓ₂} (L : Lattice c ℓ₁ ℓ₂) where

open Lattice L renaming (Carrier to A)
open import Data.Integer.Base using (ℤ; +_; _+_; _-_; _*_; 0ℤ; -_) renaming (_≤_ to _≤ᶻ_)
import Data.Integer.Properties as ZP
open import Data.Integer.Tactic.RingSolver using (solve-∀)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality as PE using (_≡_)
open import Lattice.Valued L using (Valuation; Strict; module Valuation)
import HN.Slope L as S
import HN.TateTwist L as TT
import HN.WeakAdmissibility L as WA

module Core (V : Valuation) (strict : Strict V) (tH tN : A → ℤ)
            (D-cong : ∀ {x y} → x ≈ y → tH x - tN x ≡ tH y - tN y)
            (D-super : ∀ x y → (tH x - tN x) + (tH y - tN y) ≤ᶻ (tH (x ∧ y) - tN (x ∧ y)) + (tH (x ∨ y) - tN (x ∨ y)))
            (n : ℤ) where
  open Valuation V
  module W = WA.Core V strict tH tN D-cong D-super
  module T = TT.Core V strict W.D D-cong D-super n

  tH′ : A → ℤ
  tH′ x = tH x + n * + val x

  -- the twisted pair's degree is the twist of D, pointwise
  D≡ : ∀ x → tH′ x - tN x ≡ T.D′ x
  D≡ x = ident (tH x) (tN x) n (+ val x)
    where
    ident : ∀ h m n r → (h + n * r) - m ≡ (h - m) + n * r
    ident = solve-∀

  D-cong′ : ∀ {x y} → x ≈ y → tH′ x - tN x ≡ tH′ y - tN y
  D-cong′ {x} {y} e = PE.trans (D≡ x) (PE.trans (T.cong′ e) (PE.sym (D≡ y)))

  D-super′ : ∀ x y → (tH′ x - tN x) + (tH′ y - tN y) ≤ᶻ (tH′ (x ∧ y) - tN (x ∧ y)) + (tH′ (x ∨ y) - tN (x ∨ y))
  D-super′ x y = PE.subst₂ _≤ᶻ_ (PE.sym (PE.cong₂ _+_ (D≡ x) (D≡ y)))
                                (PE.sym (PE.cong₂ _+_ (D≡ (x ∧ y)) (D≡ (x ∨ y)))) (T.super′ x y)

  module W′ = WA.Core V strict tH′ tN D-cong′ D-super′

  -- the slope defect depends on the degree only through its values
  G-pointwise : ∀ a p q x → W′.S₀.G a p q x ≡ T.S₁.G a p q x
  G-pointwise a p q x = PE.cong₂ (λ u v → (+ q) * (u - v) - p * (W′.S₀.ρ x - W′.S₀.ρ a)) (D≡ x) (D≡ a)
    where open import Data.Nat.Base using (ℕ)

  max-pointwise : ∀ a b p q → W′.S₀.Max a b p q → T.S₁.Max a b p q
  max-pointwise a b p q m x a≤x x≤b = PE.subst (_≤ᶻ 0ℤ) (G-pointwise a p q x) (m x a≤x x≤b)

  max-pointwise⁻¹ : ∀ a b p q → T.S₁.Max a b p q → W′.S₀.Max a b p q
  max-pointwise⁻¹ a b p q m x a≤x x≤b = PE.subst (_≤ᶻ 0ℤ) (PE.sym (G-pointwise a p q x)) (m x a≤x x≤b)

  -- slope −n for D is slope 0 for the twist
  shift : (- n) + n * + 1 ≡ 0ℤ
  shift = ident n
    where
    ident : ∀ n → (- n) + n * + 1 ≡ 0ℤ
    ident = solve-∀

  -- Max of slope 0 for the twisted pair gives slope −n for D.
  twist-slope : ∀ {a b} → W′.S₀.Max a b 0ℤ 1 → W.S₀.Max a b (- n) 1
  twist-slope {a} {b} m = T.untwist-max a b (- n) 1
    (PE.subst (λ p → T.S₁.Max a b p 1) (PE.sym shift) (max-pointwise a b 0ℤ 1 m))

  -- Weak admissibility of the twisted pair: slope −n and total degree −n · rank for D.
  twist-weakly-admissible : ∀ {a b} → W′.WeaklyAdmissible a b →
    W.S₀.Max a b (- n) 1 × (W.D b - W.D a ≡ (- n) * (+ val b - + val a))
  twist-weakly-admissible {a} {b} wa with W′.weakly-admissible⇒ wa
  ... | m , z = twist-slope m , ZP.i-j≡0⇒i≡j (W.D b - W.D a) ((- n) * (+ val b - + val a))
                                  (PE.trans (ident (tH b) (tH a) (tN b) (tN a) n (+ val b) (+ val a)) z)
    where
    ident : ∀ hb ha nb na n rb ra →
      ((hb - nb) - (ha - na)) - ((- n) * (rb - ra)) ≡ ((hb + n * rb) - nb) - ((ha + n * ra) - na)
    ident = solve-∀

  -- Conversely, slope −n and total degree −n · rank for D give weak admissibility of the twisted pair.
  untwist-slope : ∀ {a b} → W.S₀.Max a b (- n) 1 → W′.S₀.Max a b 0ℤ 1
  untwist-slope {a} {b} m = max-pointwise⁻¹ a b 0ℤ 1
    (PE.subst (λ p → T.S₁.Max a b p 1) shift (T.twist-max a b (- n) 1 m))

  twist-weakly-admissible⇐ : ∀ {a b} →
    W.S₀.Max a b (- n) 1 × (W.D b - W.D a ≡ (- n) * (+ val b - + val a)) → W′.WeaklyAdmissible a b
  twist-weakly-admissible⇐ {a} {b} (m , z) = W′.weakly-admissible⇐ (untwist-slope m , total)
    where
    ident : ∀ hb ha nb na n rb ra →
      ((hb + n * rb) - nb) - ((ha + n * ra) - na) ≡ (((hb - nb) - (ha - na)) - ((- n) * (rb - ra)))
    ident = solve-∀
    total : W′.D b - W′.D a ≡ 0ℤ
    total = PE.trans (ident (tH b) (tH a) (tN b) (tN a) n (+ val b) (+ val a))
              (PE.trans (PE.cong (λ t → t - ((- n) * (+ val b - + val a))) z) (ZP.+-inverseʳ ((- n) * (+ val b - + val a))))
