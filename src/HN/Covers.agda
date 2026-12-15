{-# OPTIONS --safe --without-K #-}
-- A cover a ⋖ m (rank gap one) is semistable: its interval has only the two endpoints, up to ≈,
-- so every slope inside it equals the slope of the whole step.
open import Relation.Binary.Lattice.Bundles using (Lattice)
module HN.Covers {c ℓ₁ ℓ₂} (L : Lattice c ℓ₁ ℓ₂) where

open Lattice L renaming (Carrier to A)
open import Data.Nat.Base as ℕ using (ℕ; suc) renaming (_<_ to _<ₙ_; _≤_ to _≤ₙ_)
open import Data.Integer.Base using (ℤ; +_; _+_; _-_; _*_; 0ℤ) renaming (_≤_ to _≤ᶻ_)
open import Data.Integer.Properties using (≤-reflexive)
open import Data.Integer.Tactic.RingSolver
open import Data.Nat.Properties as ℕP using (m≤n⇒m<n∨m≡n; n<1+n; ≤-antisym)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (inj₁; inj₂)
open import Relation.Binary.PropositionalEquality as PE using (_≡_)
open import Lattice.Valued L using (Valuation; Strict; module Valuation)
import HN.Slope L as S
import HN.Series L as Ser
import HN.Uniqueness L as U

private
  self : ∀ Da r d ρa → r * (Da - Da) - d * (ρa - ρa) ≡ 0ℤ
  self = solve-∀

module Core (V : Valuation) (strict : Strict V)
         (D : A → ℤ) (D-cong : ∀ {x y} → x ≈ y → D x ≡ D y)
         (D-super : ∀ x y → D x + D y ≤ᶻ D (x ∧ y) + D (x ∨ y)) where
  open Valuation V
  open S.Core V strict D D-cong D-super
  open Ser.Core V strict D D-cong D-super
  open U.Core V strict D D-cong D-super

  cover-semistable : ∀ {a m} → a ≤ m → val m ≡ suc (val a) → Semistable a m
  cover-semistable {a} {m} a≤m e = (a≤m , PE.subst (val a <ₙ_) (PE.sym e) (n<1+n (val a))) , mx
    where
    mx : Max a m (dg a m) (rk a m)
    mx z a≤z z≤m with m≤n⇒m<n∨m≡n (val-mono a≤z)
    ... | inj₂ eq = ≤-reflexive (PE.trans
          (PE.cong₂ (λ u v → (+ rk a m) * (u - D a) - dg a m * (v - ρ a)) (D-cong (Eq.sym (strict a≤z eq))) (PE.cong +_ (PE.sym eq)))
          (self (D a) (+ rk a m) (dg a m) (ρ a)))
    ... | inj₁ lt = ≤-reflexive (PE.trans
          (PE.cong₂ (λ u v → (+ rk a m) * (u - D a) - dg a m * (v - ρ a)) (D-cong z≈m) (PE.cong +_ ev))
          (G-top a≤m))
      where
      ev : val z ≡ val m
      ev = ≤-antisym (val-mono z≤m) (PE.subst (_≤ₙ val z) (PE.sym e) lt)
      z≈m = strict z≤m ev
