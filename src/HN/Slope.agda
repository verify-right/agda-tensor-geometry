{-# OPTIONS --safe --without-K #-}
-- Maximal-slope subobjects in a lattice with strict rank and supermodular degree.
--
-- Data: a lattice L, a strict modular valuation ρ = val (the rank), and an integer-valued degree
-- D with D x + D y ≤ D (x ∧ y) + D (x ∨ y). For a < c the slope is μ(a,c) = (D c − D a)/(ρ c − ρ a).
-- Slopes are compared by cross multiplication, so no division and no rationals are needed.
--
-- For p, q ∈ ℤ put  G a p q x = q (D x − D a) − p (ρ x − ρ a).  If q ≥ 0, G is supermodular
-- (`G-super`). Fix a ≤ b and a slope p/q (q > 0) that is maximal on (a, b]: G ≤ 0 there.
-- The candidates attaining it, G = 0, are closed under ∨ and ∧ (`attain-∨`, `attain-∧`), so a
-- candidate of greatest rank dominates every other candidate (`greatest-dominates`).
-- Source: TauCeti, Order/HarderNarasimhan/Basic.lean, `slope_sup_eq`, `DegreeMaxAttained.
-- exists_isMaxDestabilizing` (revision ad6103861cb942a2d428fa5809705027a3c65a73), reproved
-- with integer cross multiplication. The Lean proof is classical; here the extremum is an input.
open import Relation.Binary.Lattice.Bundles using (Lattice)
module HN.Slope {c ℓ₁ ℓ₂} (L : Lattice c ℓ₁ ℓ₂) where

open Lattice L renaming (Carrier to A)
open import Level using (_⊔_)
open import Data.Nat.Base as ℕ using (ℕ)
open import Data.Integer.Base using (ℤ; +_; _+_; _-_; _*_; 0ℤ; -_; +≤+; NonNegative) renaming (_≤_ to _≤ᶻ_)
open import Data.Integer.Properties using (≤-trans; ≤-refl; ≤-antisym; +-identityˡ; ≤-reflexive; +-mono-≤; +-monoˡ-≤; +-monoʳ-≤; pos-+; +-identityʳ; *-zeroʳ; *-monoˡ-≤-nonNeg; i≤j⇒0≤j-i; module ≤-Reasoning)
open import Data.Integer.Tactic.RingSolver
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality as PE using (_≡_)
open import Lattice.Valued L using (Valuation; Strict; module Valuation)

module Core (V : Valuation) (strict : Strict V)
         (D : A → ℤ) (D-cong : ∀ {x y} → x ≈ y → D x ≡ D y)
         (D-super : ∀ x y → D x + D y ≤ᶻ D (x ∧ y) + D (x ∨ y)) where
  open Valuation V

  ρ : A → ℤ
  ρ x = + val x

  ρ-modular : ∀ x y → ρ (x ∨ y) + ρ (x ∧ y) ≡ ρ x + ρ y
  ρ-modular x y = PE.trans (PE.sym (pos-+ (val (x ∨ y)) (val (x ∧ y))))
                    (PE.trans (PE.cong +_ (modular x y)) (pos-+ (val x) (val y)))

  -- G a p q x = q (D x − D a) − p (ρ x − ρ a), with a natural multiplier q.
  G : A → ℤ → ℕ → A → ℤ
  G a p q x = (+ q) * (D x - D a) - p * (ρ x - ρ a)

  private
    identity : ∀ q p Da Dx Dy Dm Dj rA rX rY rM →
      (q * (Dm - Da) - p * (rM - rA)) + (q * (Dj - Da) - p * ((rX + rY - rM) - rA))
      ≡ ((q * (Dx - Da) - p * (rX - rA)) + (q * (Dy - Da) - p * (rY - rA))) + q * ((Dm + Dj) - (Dx + Dy))
    identity = solve-∀

    ρ-join : ∀ x y → ρ (x ∨ y) ≡ (ρ x + ρ y) - ρ (x ∧ y)
    ρ-join x y = PE.trans (PE.sym (lemma (ρ (x ∨ y)) (ρ (x ∧ y))))
                    (PE.cong (λ t → t - ρ (x ∧ y)) (ρ-modular x y))
      where
      lemma : ∀ u v → (u + v) - v ≡ u
      lemma = solve-∀

  G-super : ∀ a p q x y → G a p q x + G a p q y ≤ᶻ G a p q (x ∧ y) + G a p q (x ∨ y)
  G-super a p q x y = ≤-trans (≤-reflexive (PE.sym (+-identityʳ _))) (≤-trans step (≤-reflexive (PE.sym eq)))
    where
    δ = (D (x ∧ y) + D (x ∨ y)) - (D x + D y)
    0≤δ : 0ℤ ≤ᶻ δ
    0≤δ = i≤j⇒0≤j-i (D-super x y)
    step : (G a p q x + G a p q y) + 0ℤ ≤ᶻ (G a p q x + G a p q y) + (+ q) * δ
    step = +-monoʳ-≤ (G a p q x + G a p q y) (≤-trans (≤-reflexive (PE.sym (*-zeroʳ (+ q)))) (*-monoˡ-≤-nonNeg (+ q) 0≤δ))
    eq : G a p q (x ∧ y) + G a p q (x ∨ y) ≡ (G a p q x + G a p q y) + (+ q) * δ
    eq = PE.trans (PE.cong (λ t → G a p q (x ∧ y) + ((+ q) * (D (x ∨ y) - D a) - p * (t - ρ a))) (ρ-join x y))
           (identity (+ q) p (D a) (D x) (D y) (D (x ∧ y)) (D (x ∨ y)) (ρ a) (ρ x) (ρ y) (ρ (x ∧ y)))

  ------------------------------------------------------------------
  -- Candidates attaining a maximal slope.

  -- p/q is a maximal slope on [a, b]: G ≤ 0 everywhere on the interval.
  Max : A → A → ℤ → ℕ → Set (c ⊔ ℓ₂)
  Max a b p q = ∀ x → a ≤ x → x ≤ b → G a p q x ≤ᶻ 0ℤ

  -- c attains it.
  Attain : A → A → ℤ → ℕ → A → Set ℓ₂
  Attain a b p q c = (a ≤ c) × (c ≤ b) × (G a p q c ≡ 0ℤ)

  private
    zero-sum : ∀ u v → u ≤ᶻ 0ℤ → v ≤ᶻ 0ℤ → 0ℤ ≤ᶻ u + v → u ≡ 0ℤ × v ≡ 0ℤ
    zero-sum u v hu hv h = ≤-antisym hu (≤-trans h (≤-trans (+-monoʳ-≤ u hv) (≤-reflexive (+-identityʳ u)))) ,
                           ≤-antisym hv (≤-trans h (≤-trans (+-monoˡ-≤ v hu) (≤-reflexive (+-identityˡ v))))

  attain-∧∨ : ∀ {a b p q c c′} → Max a b p q → Attain a b p q c → Attain a b p q c′ →
              Attain a b p q (c ∧ c′) × Attain a b p q (c ∨ c′)
  attain-∧∨ {a} {b} {p} {q} {c} {c′} mx (ac , cb , gc) (ac′ , c′b , gc′) =
    (∧-greatest ac ac′ , trans (x∧y≤x c c′) cb , m0) , (trans ac (x≤x∨y c c′) , ∨-least cb c′b , j0)
    where
    um = mx (c ∧ c′) (∧-greatest ac ac′) (trans (x∧y≤x c c′) cb)
    uj = mx (c ∨ c′) (trans ac (x≤x∨y c c′)) (∨-least cb c′b)
    s : 0ℤ ≤ᶻ G a p q (c ∧ c′) + G a p q (c ∨ c′)
    s = ≤-trans (≤-reflexive (PE.sym (PE.cong₂ _+_ gc gc′))) (G-super a p q c c′)
    both = zero-sum _ _ um uj s
    m0 = proj₁ both
    j0 = proj₂ both

  -- A candidate of greatest rank dominates every candidate.
  greatest-dominates : ∀ {a b p q c} → Max a b p q → Attain a b p q c →
    (∀ c′ → Attain a b p q c′ → val c′ ℕ.≤ val c) → ∀ c′ → Attain a b p q c′ → c′ ≤ c
  greatest-dominates {a} {b} {p} {q} {c} mx att best c′ att′ =
    trans (y≤x∨y c c′) (reflexive j≈c)
    where
    j = c ∨ c′
    j∈ = proj₂ (attain-∧∨ {a} {b} {p} {q} {c} {c′} mx att att′)
    j≈c : j ≈ c
    j≈c = Eq.sym (strict (x≤x∨y c c′) (≤-antisym′ (val-mono (x≤x∨y c c′)) (best j j∈)))
      where open import Data.Nat.Properties using () renaming (≤-antisym to ≤-antisym′)
