{-# OPTIONS --safe --without-K #-}
-- No two points of the circle ℚ/ℤ satisfy both
--   ‖y - (x + 1/4)‖ ≤ 1/8   and   ‖x - (y + 1/4)‖ ≤ 1/8.
-- Counterpart of PlaneNet.not_near_add_quarter in abc-lean
-- (New/Seed/Diagonalization/NoVertexReduction.lean, over ℝ), without real numbers.
--
-- Write x = X/D, y = Y/D with a common denominator D > 0 and put T = 8(Y - X).
-- Scaling the two conditions by 8D gives, for integers a, b,
--   |T - 2D - 8aD| ≤ D   and   |-T - 2D - 8bD| ≤ D.
-- Adding them gives |(4 + 8(a+b)) D| ≤ 2D, so m = 4 + 8(a+b) has |m| ≤ 2,
-- while m ≡ 4 (mod 8).  Only T, D, a, b occur, so the statement is over ℤ.
module Arithmetic.NearAddQuarter where

open import Data.Empty using (⊥)
open import Data.Integer.Base as ℤ using (ℤ; +_; -[1+_]; _+_; _-_; _*_; -_; _≤_; Positive; NonNegative)
import Data.Integer.Properties as ℤP
open import Data.Integer.Solver using (module +-*-Solver)

open import Data.Nat.Base as ℕ using (ℕ)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; cong)

private
  open ℤP.≤-Reasoning
  open +-*-Solver

  2ℤ 4ℤ 6ℤ 8ℤ : ℤ
  2ℤ = + 2
  4ℤ = + 4
  6ℤ = + 6
  8ℤ = + 8

mul8 : ∀ {x y} → x ≤ y → 8ℤ * x ≤ 8ℤ * y
mul8 {x} {y} x≤y = ℤP.≤-trans (ℤP.≤-reflexive (ℤP.*-comm 8ℤ x))
  (ℤP.≤-trans (ℤP.*-monoʳ-≤-nonNeg 8ℤ x≤y) (ℤP.≤-reflexive (ℤP.*-comm y 8ℤ)))

-- Integer core: no integer c has 2 + 8c ≤ 0 ≤ 6 + 8c.
no-integer-between : ∀ c → 2ℤ + 8ℤ * c ≤ + 0 → + 0 ≤ 6ℤ + 8ℤ * c → ⊥
no-integer-between (+ k) h _ with ℤP.≤-trans (ℤP.+-monoʳ-≤ 2ℤ (mul8 {+ 0} {+ k} (ℤ.+≤+ ℕ.z≤n))) h
... | ℤ.+≤+ ()
no-integer-between (-[1+ k ]) _ g with ℤP.≤-trans g (ℤP.+-monoʳ-≤ 6ℤ (mul8 { -[1+ k ]} { -[1+ 0 ]} (ℤ.-≤- ℕ.z≤n)))
... | ()

-- Main statement, over ℤ.  P₁ = T - 2D - 8aD and P₂ = -T - 2D - 8bD are the
-- scaled distances of y - x and x - y from 1/4 + ℤ; each lies in [-D, D].
not-near-add-quarter :
  (T D a b : ℤ) .{{_ : Positive D}} →
  let P₁ = T - 2ℤ * D - 8ℤ * a * D
      P₂ = - T - 2ℤ * D - 8ℤ * b * D in
  (- D ≤ P₁) → (P₁ ≤ D) → (- D ≤ P₂) → (P₂ ≤ D) → ⊥
not-near-add-quarter T D a b lo₁ hi₁ lo₂ hi₂ = no-integer-between (a + b) low high
  where
    open ℤP.≤-Reasoning
    c = a + b
    P₁ = T - 2ℤ * D - 8ℤ * a * D
    P₂ = - T - 2ℤ * D - 8ℤ * b * D
    sumLo : - D - D ≤ P₁ + P₂
    sumLo = ℤP.+-mono-≤ lo₁ lo₂
    sumHi : P₁ + P₂ ≤ D + D
    sumHi = ℤP.+-mono-≤ hi₁ hi₂

    eqLow : (2ℤ + 8ℤ * c) * D ≡ (- D - D) - (P₁ + P₂)
    eqLow = solve 4 (λ T D a b → (con (+ 2) :+ con (+ 8) :* (a :+ b)) :* D :=
                       ((:- D :- D) :- ((T :- con (+ 2) :* D :- con (+ 8) :* a :* D) :+ (:- T :- con (+ 2) :* D :- con (+ 8) :* b :* D)))) refl T D a b
    eqHigh : (6ℤ + 8ℤ * c) * D ≡ (D + D) - (P₁ + P₂)
    eqHigh = solve 4 (λ T D a b → (con (+ 6) :+ con (+ 8) :* (a :+ b)) :* D :=
                       ((D :+ D) :- ((T :- con (+ 2) :* D :- con (+ 8) :* a :* D) :+ (:- T :- con (+ 2) :* D :- con (+ 8) :* b :* D)))) refl T D a b

    low : 2ℤ + 8ℤ * c ≤ + 0
    low = ℤP.*-cancelʳ-≤-pos _ (+ 0) D (begin
      (2ℤ + 8ℤ * c) * D       ≡⟨ eqLow ⟩
      (- D - D) - (P₁ + P₂)  ≤⟨ ℤP.i≤j⇒i-j≤0 sumLo ⟩
      + 0                     ≡⟨ ℤP.*-zeroˡ D ⟨
      + 0 * D                 ∎)
    high : + 0 ≤ 6ℤ + 8ℤ * c
    high = ℤP.*-cancelʳ-≤-pos (+ 0) _ D (begin
      + 0 * D                 ≡⟨ ℤP.*-zeroˡ D ⟩
      + 0                     ≤⟨ ℤP.i≤j⇒0≤j-i sumHi ⟩
      (D + D) - (P₁ + P₂)    ≡⟨ eqHigh ⟨
      (6ℤ + 8ℤ * c) * D       ∎)
