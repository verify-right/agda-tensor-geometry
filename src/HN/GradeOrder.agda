{-# OPTIONS --safe --without-K #-}
-- The integer grades of an HN series do not increase along the series.
--
-- gradeH h i = (N / rᵢ) dᵢ is the slope of step i with denominator N cleared (`HN.Flag`). The
-- strict slope decrease built into `HNFrom` (`stepF`) therefore gives
--     gradeH h (i+1) < gradeH h i         for i + 1 < lenH h          (`grade-desc`).
-- Past the last step `gradeH` is 0, which may exceed a negative last slope, so the clamped
-- grading `gradeC h i = gradeH h (min i (lenH h − 1))` is the non-increasing extension (`gradeC-desc`).
open import Relation.Binary.Lattice.Bundles using (Lattice)
module HN.GradeOrder {c ℓ₁ ℓ₂} (L : Lattice c ℓ₁ ℓ₂) where

open Lattice L renaming (Carrier to A)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _∸_) renaming (_*_ to _*ₙ_; _<_ to _<ₙ_; _≤_ to _≤ₙ_)
open import Data.Nat.Base using (s≤s; z≤n; _⊓_)
import Data.Nat.Properties as ℕP
open import Data.Nat.Properties using (m≤n⇒m⊓n≡m; m≥n⇒m⊓n≡n)
open import Relation.Nullary using (yes; no)
open import Data.Integer.Base using (ℤ; +_; _+_; _-_; _*_; 0ℤ; NonNegative) renaming (_≤_ to _≤ᶻ_; _<_ to _<ᶻ_)
open import Data.Integer.Properties using (≤-trans; ≤-reflexive; <⇒≤; *-monoʳ-≤-nonNeg; *-monoˡ-≤-nonNeg; pos-*)
open import Data.Integer.Tactic.RingSolver
open import Data.Product.Base using (proj₁; proj₂)
open import Relation.Binary.PropositionalEquality as PE using (_≡_)
open import Lattice.Valued L using (Valuation; Strict; module Valuation)
import HN.Slope L as S
import HN.Series L as Ser
import HN.Chainwise L as CW
import HN.Flag L as FL

module Core (V : Valuation) (strict : Strict V)
         (D : A → ℤ) (D-cong : ∀ {x y} → x ≈ y → D x ≡ D y)
         (D-super : ∀ x y → D x + D y ≤ᶻ D (x ∧ y) + D (x ∨ y)) where
  open Valuation V
  open S.Core V strict D D-cong D-super
  open Ser.Core V strict D D-cong D-super
  open CW.Core V strict D D-cong D-super
  open FL.Core V strict D D-cong D-super

  grade-step : ∀ (k r : ℕ) (n : ℕ) (dd d₂ : ℤ) →
    (d₂ * (+ k)) ≤ᶻ (dd * (+ r)) →
    (+ k) * ((+ n) * d₂) ≤ᶻ (+ (r *ₙ n)) * dd
  grade-step k r n dd d₂ le =
    ≤-trans (≤-reflexive (re₁ (+ k) (+ n) d₂))
      (≤-trans (*-monoˡ-≤-nonNeg (+ n) le)
        (≤-reflexive (PE.trans (re₂ (+ n) dd (+ r)) (PE.cong (λ t → t * dd) (PE.sym (pos-* r n))))))
    where re₁ : ∀ k n d → k * (n * d) ≡ n * (d * k)
          re₁ = solve-∀
          re₂ : ∀ n dd r → n * (dd * r) ≡ (r * n) * dd
          re₂ = solve-∀

  -- strict slope decrease, from the second step on
  grade-desc : ∀ {p q a b} (h : HNFrom p q a b) i → suc (suc i) ≤ₙ lenH h → gradeH h (suc i) ≤ᶻ gradeH h i
  grade-desc (nilF _) i ()
  grade-desc (stepF _ _ _ (nilF _)) i (s≤s ())
  grade-desc {a = a} (stepF {m = m} _ _ _ rest@(stepF {m = m′} sem′ _ ok′ rest′)) zero _ =
    grade-step (rk a m) (rk m m′) (denom rest′) (dg a m) (D m′ - D m) le
    where
    le : (D m′ - D m) * (+ rk a m) ≤ᶻ dg a m * (+ rk m m′)
    le = <⇒≤ (PE.subst (λ t → (D m′ - D m) * (+ rk a m) <ᶻ dg a m * t) (PE.sym (cast (proj₁ (proj₁ sem′)))) ok′)
  grade-desc {a = a} (stepF {m = m} _ _ _ rest@(stepF _ _ _ _)) (suc i) (s≤s le) =
    monoK (rk a m) (grade-desc rest i le)
    where
    monoK : ∀ (k : ℕ) {x y : ℤ} → x ≤ᶻ y → (+ k) * x ≤ᶻ (+ k) * y
    monoK k xy = *-monoˡ-≤-nonNeg (+ k) xy

  -- Clamped grading: constant after the last step.
  gradeC : ∀ {p q a b} → HNFrom p q a b → ℕ → ℤ
  gradeC h i = gradeH h (i ⊓ (lenH h ∸ 1))

  gradeC-agree : ∀ {p q a b} (h : HNFrom p q a b) i → suc i ≤ₙ lenH h → gradeC h i ≡ gradeH h i
  gradeC-agree h i lt = PE.cong (gradeH h) (m≤n⇒m⊓n≡m (ℕP.∸-monoˡ-≤ 1 lt))

  gradeC-desc : ∀ {p q a b} (h : HNFrom p q a b) k → gradeC h (suc k) ≤ᶻ gradeC h k
  gradeC-desc h k with suc (suc k) ℕP.≤? lenH h
  ... | yes lt = ≤-trans (≤-reflexive (gradeC-agree h (suc k) lt)) (≤-trans (grade-desc h k lt) (≤-reflexive (PE.sym (gradeC-agree h k (ℕP.≤-trans (ℕP.n≤1+n _) lt)))))
  ... | no ¬lt = ≤-reflexive (PE.cong (gradeH h) (PE.trans (m≥n⇒m⊓n≡n (ℕP.m≤n⇒m≤1+n ge)) (PE.sym (m≥n⇒m⊓n≡n ge))))
    where ge : lenH h ∸ 1 ≤ₙ _
          ge = ℕP.∸-monoˡ-≤ 1 (ℕP.≤-pred (ℕP.≰⇒> ¬lt))
