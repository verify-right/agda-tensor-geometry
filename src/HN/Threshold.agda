{-# OPTIONS --safe --without-K #-}
-- Greatest and least maximizers of the threshold objective Q_t = D − t·ρ along an HN series.
--
-- For a threshold t = P/Q put G a P Q x = Q·(D x − D a) − P·(ρ x − ρ a) = Q·(Q_t x − Q_t a).
-- For an HN series, the greatest maximizer of Q_t on [a, b] is the last breakpoint reached while
-- the step slopes are ≥ t (`greatest`); the least maximizer is the last reached while they are
-- > t (`least`). They differ exactly when t equals a step slope. The proofs use the dominance
-- bound of `HN.Uniqueness` (all slopes in [a, b] are at most the first step's), supermodularity
-- of G, and the shift G a = G a m + G m above m.
open import Relation.Binary.Lattice.Bundles using (Lattice)
module HN.Threshold {c ℓ₁ ℓ₂} (L : Lattice c ℓ₁ ℓ₂) where

open Lattice L renaming (Carrier to A)
open import Level using (_⊔_)
open import Data.Nat.Base as ℕ using (ℕ; _∸_) renaming (_<_ to _<ₙ_; _≤_ to _≤ₙ_)
open import Data.Integer.Base using (+<+; +≤+; ℤ; +_; _+_; _-_; _*_; 0ℤ; -_) renaming (_≤_ to _≤ᶻ_; _<_ to _<ᶻ_)
open import Data.Integer.Properties using (≤-trans; ≤-antisym; ≤-reflexive; <-irrefl; <-≤-trans; ≤-<-trans; <-cmp; <⇒≤; i≤j⇒i-j≤0; i-j≤0⇒i≤j; +-mono-≤; +-mono-≤-<; +-monoˡ-≤; +-monoʳ-≤; +-cancelˡ-≤; *-comm; +-identityʳ; +-inverseʳ)
open import Data.Integer.Tactic.RingSolver
open import Data.Nat.Properties as ℕP using (m<n⇒0<n∸m) renaming (<⇒≱ to <ₙ⇒≱; ≤-antisym to ≤ₙ-antisym; <-cmp to <ₙ-cmp)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Relation.Nullary.Negation using (contradiction)
open import Relation.Binary.Definitions using (tri<; tri≈; tri>)
open import Relation.Binary.PropositionalEquality as PE using (_≡_)
open import Lattice.Valued L using (Valuation; Strict; module Valuation)
import HN.Slope L as S
import HN.Series L as Ser
import HN.Uniqueness L as U
open import HN.ThresholdArith

private
  Gadd-ring : ∀ Q P Da Dm Dx ρa ρm ρx →
    Q * (Dx - Da) - P * (ρx - ρa) ≡ (Q * (Dm - Da) - P * (ρm - ρa)) + (Q * (Dx - Dm) - P * (ρx - ρm))
  Gadd-ring = solve-∀

  Gself-ring : ∀ Q P Da ρa → Q * (Da - Da) - P * (ρa - ρa) ≡ 0ℤ
  Gself-ring = solve-∀

module Core (V : Valuation) (strict : Strict V)
         (D : A → ℤ) (D-cong : ∀ {x y} → x ≈ y → D x ≡ D y)
         (D-super : ∀ x y → D x + D y ≤ᶻ D (x ∧ y) + D (x ∨ y)) where
  open Valuation V
  open S.Core V strict D D-cong D-super
  open Ser.Core V strict D D-cong D-super
  open U.Core V strict D D-cong D-super

  Gadd : ∀ a m P Q x → G a P Q x ≡ G a P Q m + G m P Q x
  Gadd a m P Q x = Gadd-ring (+ Q) P (D a) (D m) (D x) (ρ a) (ρ m) (ρ x)

  Gself : ∀ a P Q → G a P Q a ≡ 0ℤ
  Gself a P Q = Gself-ring (+ Q) P (D a) (ρ a)

  -- Maximizers of G a P Q over [a, b].
  record Result (P : ℤ) (Q : ℕ) (a b : A) : Set (c ⊔ ℓ₁ ⊔ ℓ₂) where
    field
      H     : A
      a≤H   : a ≤ H
      H≤b   : H ≤ b
      max   : ∀ y → a ≤ y → y ≤ b → G a P Q y ≤ᶻ G a P Q H

  IsMax : ℤ → ℕ → A → A → A → Set (c ⊔ ℓ₂)
  IsMax P Q a b x = ∀ y → a ≤ y → y ≤ b → G a P Q y ≤ᶻ G a P Q x

  pos-rk : ∀ {a m} → val a <ₙ val m → 0ℤ <ᶻ + rk a m
  pos-rk a<m = +<+ (m<n⇒0<n∸m a<m)

  module Steps {a m b : A} (sem : Semistable a m) (m≤b : m ≤ b) (ih : Ok (dg a m) (rk a m) m b) (P : ℤ) (Q : ℕ) where
    module St = Step {a} {m} {b} sem m≤b ih
    a≤m : a ≤ m
    a≤m = proj₁ (proj₁ sem)
    a<m : val a <ₙ val m
    a<m = proj₂ (proj₁ sem)
    d : ℤ
    d = dg a m
    r : ℕ
    r = rk a m

    -- rank increment of z above a, z ≤ m
    T≤r : ∀ z → a ≤ z → z ≤ m → ρ z - ρ a ≤ᶻ + r
    T≤r z a≤z z≤m = ≤-trans (+-monoˡ-≤ (- ρ a) (+≤+ (val-mono z≤m))) (≤-reflexive (PE.sym (cast a≤m)))

    h-slope : ∀ z → a ≤ z → z ≤ b → (+ r) * (D z - D a) ≤ᶻ d * (ρ z - ρ a)
    h-slope z a≤z z≤b = i-j≤0⇒i≤j (St.bound z a≤z z≤b)

    cast-G : G a P Q m ≡ (+ Q) * d - P * (+ r)
    cast-G = PE.cong (λ w → (+ Q) * d - P * w) (PE.sym (cast a≤m))

    -- slope of the step ≥ threshold: G a P Q increases up to m.
    incr≤ : P * (+ r) ≤ᶻ d * (+ Q) → ∀ z → a ≤ z → z ≤ m → G a P Q z ≤ᶻ G a P Q m
    incr≤ s z a≤z z≤m = PE.subst (G a P Q z ≤ᶻ_) (PE.sym cast-G)
      (ge-increment d P (D z - D a) (ρ z - ρ a) (+ r) Q (pos-rk a<m) (h-slope z a≤z (trans z≤m m≤b)) s (T≤r z a≤z z≤m))

    incr< : P * (+ r) <ᶻ d * (+ Q) → ∀ z → a ≤ z → z ≤ m → val z <ₙ val m → G a P Q z <ᶻ G a P Q m
    incr< s z a≤z z≤m z<m = PE.subst (G a P Q z <ᶻ_) (PE.sym cast-G)
      (ge-increment< d P (D z - D a) (ρ z - ρ a) (+ r) Q (pos-rk a<m) (h-slope z a≤z (trans z≤m m≤b)) s
        (<-≤-trans (PE.subst (ρ z - ρ a <ᶻ_) PE.refl (+-monoˡ-< (- ρ a) (+<+ z<m))) (≤-reflexive (PE.sym (cast a≤m)))))
      where open import Data.Integer.Properties using (+-monoˡ-<)

    pos-T : ∀ x → a ≤ x → 0ℤ ≤ᶻ ρ x - ρ a
    pos-T x a≤x = PE.subst (0ℤ ≤ᶻ_) (cast a≤x) (+≤+ ℕ.z≤n)

    -- slope of the step ≤ threshold: no element of [a, b] beats a.
    decr≤ : d * (+ Q) ≤ᶻ P * (+ r) → ∀ x → a ≤ x → x ≤ b → G a P Q x ≤ᶻ 0ℤ
    decr≤ s x a≤x x≤b = i≤j⇒i-j≤0′ (≤-trans (≤-reflexive (*-comm (+ Q) (D x - D a)))
      (le-bound d P (D x - D a) (ρ x - ρ a) (+ r) Q (pos-rk a<m) (pos-T x a≤x) (h-slope x a≤x x≤b) s))
      where i≤j⇒i-j≤0′ = i≤j⇒i-j≤0

    decr< : d * (+ Q) <ᶻ P * (+ r) → ∀ x → a ≤ x → x ≤ b → val a <ₙ val x → G a P Q x <ᶻ 0ℤ
    decr< s x a≤x x≤b a<x = U.lt⇒neg (PE.subst (_<ᶻ P * (ρ x - ρ a)) (*-comm (D x - D a) (+ Q))
      (le-bound< d P (D x - D a) (ρ x - ρ a) (+ r) Q (pos-rk a<m)
        (PE.subst (0ℤ <ᶻ_) (cast a≤x) (+<+ (m<n⇒0<n∸m a<x))) (h-slope x a≤x x≤b) s))
