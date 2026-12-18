{-# OPTIONS --safe --without-K #-}
-- Strassen's 7-multiplication scheme computes the 2×2 product: the correctness half of
-- the certificate whose cost half is `Algebra.RecursiveCost.strassen-cert`.
--
-- For a 2×2 matrix with entries a b / c d times e f / g h, the scheme forms seven products
--     m₁ = (a + d)(e + h)   m₂ = (c + d) e    m₃ = a (f − h)   m₄ = d (g − e)
--     m₅ = (a + b) h        m₆ = (c − a)(e + f)   m₇ = (b − d)(g + h)
-- and recovers the entries as m₁ + m₄ − m₅ + m₇, m₃ + m₅, m₂ + m₄, m₁ − m₂ + m₃ + m₆.
-- `strassen-correct` proves that these equal the entries of the standard product over ℤ, as an
-- identity of integer polynomials. The identity uses only commutative-ring axioms in the entries.
-- It holds with blocks in place of scalars too (the recursion in `Algebra.RecursiveCost`), because
-- every product above keeps its left factor on the left; that block version needs a noncommutative
-- ring and is not proved here. Source: V. Strassen, "Gaussian elimination is not optimal",
-- Numer. Math. 13 (1969), 354–356.
module Algebra.StrassenCorrect where

open import Data.Integer.Base using (ℤ; _+_; _-_; _*_; +_)
open import Data.Integer.Tactic.RingSolver using (solve-∀)
open import Data.Product.Base using (_×_; _,_)
open import Relation.Binary.PropositionalEquality as PE using (_≡_)

record M2 : Set where
  constructor mat
  field a b c d : ℤ

open M2

-- The standard product, 8 multiplications.
standard : M2 → M2 → M2
standard x y = mat (a x * a y + b x * c y) (a x * b y + b x * d y)
                   (c x * a y + d x * c y) (c x * b y + d x * d y)

-- Strassen, 7 multiplications.
strassen : M2 → M2 → M2
strassen x y = mat (m₁ + m₄ - m₅ + m₇) (m₃ + m₅) (m₂ + m₄) (m₁ - m₂ + m₃ + m₆)
  where
  m₁ = (a x + d x) * (a y + d y)
  m₂ = (c x + d x) * a y
  m₃ = a x * (b y - d y)
  m₄ = d x * (c y - a y)
  m₅ = (a x + b x) * d y
  m₆ = (c x - a x) * (a y + b y)
  m₇ = (b x - d x) * (c y + d y)

private
  e₁₁ : ∀ a b c d e f g h → ((a + d) * (e + h) + d * (g - e)) - (a + b) * h + (b - d) * (g + h) ≡ a * e + b * g
  e₁₁ = solve-∀
  e₁₂ : ∀ a b c d e f g h → a * (f - h) + (a + b) * h ≡ a * f + b * h
  e₁₂ = solve-∀
  e₂₁ : ∀ a b c d e f g h → (c + d) * e + d * (g - e) ≡ c * e + d * g
  e₂₁ = solve-∀
  e₂₂ : ∀ a b c d e f g h → ((a + d) * (e + h) - (c + d) * e) + a * (f - h) + (c - a) * (e + f) ≡ c * f + d * h
  e₂₂ = solve-∀

mat-cong : ∀ {p p′ q q′ r r′ s s′} → p ≡ p′ → q ≡ q′ → r ≡ r′ → s ≡ s′ → mat p q r s ≡ mat p′ q′ r′ s′
mat-cong PE.refl PE.refl PE.refl PE.refl = PE.refl

strassen-correct : ∀ x y → strassen x y ≡ standard x y
strassen-correct (mat a b c d) (mat e f g h) =
  mat-cong (e₁₁ a b c d e f g h) (e₁₂ a b c d e f g h) (e₂₁ a b c d e f g h) (e₂₂ a b c d e f g h)

-- Executable: the two products agree on a concrete pair.
private
  x₀ y₀ : M2
  x₀ = mat (+ 1) (+ 2) (+ 3) (+ 4)
  y₀ = mat (+ 5) (+ 6) (+ 7) (+ 8)

  example : strassen x₀ y₀ ≡ mat (+ 19) (+ 22) (+ 43) (+ 50)
  example = PE.refl
