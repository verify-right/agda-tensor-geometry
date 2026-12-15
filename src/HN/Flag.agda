{-# OPTIONS --safe --without-K #-}
-- An HN series as an indexed flag with integer grades.
--
-- `chainH h : ℕ → A` lists the breakpoints a = c₀ ≤ c₁ ≤ … (constant after the last, which is ≈ b).
-- `gradeH h i = (N / rᵢ) · dᵢ`, with N = `denom h`, is the slope of step i with denominator N cleared.
-- Facts: Σᵢ gradeH i · (ρ(x∧cᵢ₊₁) − ρ(x∧cᵢ)) = wsumC h x          (`wsumC-sum`)
--        gradeH i · rank i = N · (D cᵢ₊₁ − D cᵢ)                  (`grade-rank`, exactness at every step)
open import Relation.Binary.Lattice.Bundles using (Lattice)
module HN.Flag {c ℓ₁ ℓ₂} (L : Lattice c ℓ₁ ℓ₂) where

open Lattice L renaming (Carrier to A)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _∸_) renaming (_*_ to _*ₙ_)
open import Data.Integer.Base using (ℤ; +_; _+_; _-_; _*_; 0ℤ)
open import Data.Integer.Properties using (pos-*)
open import Data.Integer.Tactic.RingSolver
open import Data.Product.Base using (proj₁)
open import Relation.Binary.PropositionalEquality as PE using (_≡_)
open import Lattice.Valued L using (Valuation; Strict; module Valuation)
open import Finite.SumZ
import HN.Slope L as S
import HN.Series L as Ser
import HN.Chainwise L as CW

module Core (V : Valuation) (strict : Strict V)
         (D : A → ℤ) (D-cong : ∀ {x y} → x ≈ y → D x ≡ D y)
         (D-super : ∀ x y → D x + D y Data.Integer.Base.≤ D (x ∧ y) + D (x ∨ y)) where
  open Valuation V
  open S.Core V strict D D-cong D-super
  open Ser.Core V strict D D-cong D-super
  open CW.Core V strict D D-cong D-super

  chainH : ∀ {p q a b} → HNFrom p q a b → ℕ → A
  chainH {a = a} _ zero = a
  chainH {a = a} (nilF _) (suc _) = a
  chainH (stepF _ _ _ rest) (suc i) = chainH rest i

  gradeH : ∀ {p q a b} → HNFrom p q a b → ℕ → ℤ
  gradeH (nilF _) _ = 0ℤ
  gradeH {a = a} (stepF {m = m} _ _ _ rest) zero = (+ denom rest) * dg a m
  gradeH {a = a} (stepF {m = m} _ _ _ rest) (suc i) = (+ rk a m) * gradeH rest i

  lenH : ∀ {p q a b} → HNFrom p q a b → ℕ
  lenH (nilF _) = 0
  lenH (stepF _ _ _ rest) = suc (lenH rest)

  rankH : ∀ {p q a b} (h : HNFrom p q a b) → ℕ → ℕ
  rankH h i = val (chainH h (suc i)) ∸ val (chainH h i)

  chain-up : ∀ {p q a b} (h : HNFrom p q a b) i → chainH h i ≤ chainH h (suc i)
  chain-up (nilF _) zero = refl
  chain-up (nilF _) (suc _) = refl
  chain-up (stepF sem _ _ _) zero = proj₁ (proj₁ sem)
  chain-up (stepF _ _ _ rest) (suc i) = chain-up rest i

  chain-lo : ∀ {p q a b} (h : HNFrom p q a b) i → a ≤ chainH h i
  chain-lo (nilF _) zero = refl
  chain-lo (nilF _) (suc _) = refl
  chain-lo (stepF _ _ _ _) zero = refl
  chain-lo (stepF sem _ _ rest) (suc i) = trans (proj₁ (proj₁ sem)) (chain-lo rest i)

  chain-hi : ∀ {p q a b} (h : HNFrom p q a b) i → chainH h i ≤ b
  chain-hi (nilF a≈b) zero = reflexive a≈b
  chain-hi (nilF a≈b) (suc _) = reflexive a≈b
  chain-hi (stepF sem m≤b _ _) zero = trans (proj₁ (proj₁ sem)) m≤b
  chain-hi (stepF _ _ _ rest) (suc i) = chain-hi rest i

  chain-end : ∀ {p q a b} (h : HNFrom p q a b) → b ≤ chainH h (lenH h)
  chain-end (nilF a≈b) = reflexive (Eq.sym a≈b)
  chain-end (stepF _ _ _ rest) = chain-end rest

  wsumC-sum : ∀ {p q a b} (h : HNFrom p q a b) x →
    wsumC h x ≡ sumZ (lenH h) (λ i → gradeH h i * (ρ (x ∧ chainH h (suc i)) - ρ (x ∧ chainH h i)))
  wsumC-sum (nilF _) x = PE.refl
  wsumC-sum {a = a} (stepF {m = m} _ _ _ rest) x =
    PE.trans (PE.cong (λ t → (+ denom rest) * dg a m * (ρ (x ∧ m) - ρ (x ∧ a)) + t)
               (PE.trans (PE.cong (λ t → (+ rk a m) * t) (wsumC-sum rest x))
                 (PE.trans (PE.sym (sumZ-scale (lenH rest) (+ rk a m) _))
                   (sumZ-cong (lenH rest) (λ i _ → PE.sym (assoc (+ rk a m) (gradeH rest i) _))))))
      (PE.sym (sumZ-head (lenH rest) _))
    where assoc : ∀ r g u → (r * g) * u ≡ r * (g * u)
          assoc = solve-∀

  -- Exactness: gradeᵢ · rankᵢ = N · (D cᵢ₊₁ − D cᵢ).
  grade-rank : ∀ {p q a b} (h : HNFrom p q a b) i →
    gradeH h i * (+ rankH h i) ≡ (+ denom h) * (D (chainH h (suc i)) - D (chainH h i))
  grade-rank {a = a} (nilF _) zero = PE.sym (z (D a))
    where z : ∀ d → (+ 1) * (d - d) ≡ 0ℤ
          z = solve-∀
  grade-rank {a = a} (nilF _) (suc _) = PE.sym (z (D a))
    where z : ∀ d → (+ 1) * (d - d) ≡ 0ℤ
          z = solve-∀
  grade-rank {a = a} (stepF {m = m} _ _ _ rest) zero =
    PE.trans (PE.cong (λ t → (+ denom rest) * dg a m * t) PE.refl)
      (PE.trans (r (+ denom rest) (dg a m) (+ rk a m)) (PE.cong (λ t → t * (D m - D a)) (PE.sym (pos-* (rk a m) (denom rest)))))
    where r : ∀ n d k → n * d * k ≡ (k * n) * d
          r = solve-∀
  grade-rank {a = a} (stepF {m = m} _ _ _ rest) (suc i) =
    PE.trans (r (+ rk a m) (gradeH rest i) (+ rankH rest i))
      (PE.trans (PE.cong (λ t → (+ rk a m) * t) (grade-rank rest i))
        (PE.trans (r₂ (+ rk a m) (+ denom rest) (D (chainH rest (suc i)) - D (chainH rest i)))
          (PE.cong (λ t → t * (D (chainH rest (suc i)) - D (chainH rest i))) (PE.sym (pos-* (rk a m) (denom rest))))))
    where r : ∀ k g n → (k * g) * n ≡ k * (g * n)
          r = solve-∀
          r₂ : ∀ k n e → k * (n * e) ≡ (k * n) * e
          r₂ = solve-∀
