{-# OPTIONS --safe --without-K #-}
-- Obstruction over ℚ: the form x² + y² is not a product of two linear forms with rational
-- coefficients.
--
-- Why this matters for pencils.  The pencil (I, J) with J = [[0,−1],[1,0]] has
-- det(xI + yJ) = x² + y².  If a 2 × 2 × 2 tensor is a sum of two pure terms u_m ⊗ v_m ⊗ w_m, then
-- its pencil is xA + yB = Σ_m ℓ_m(x,y) v_m w_mᵀ with linear forms ℓ_m(x,y) = u_m(0)x + u_m(1)y,
-- so the determinant is det[v₀ v₁] · det[w₀ w₁] · ℓ₀ ℓ₁, a scalar times a product of two linear
-- forms (multiplicativity of the determinant for the product V diag(ℓ₀,ℓ₁) Wᵀ).
-- Hence a family of two-term decompositions of this pencil by curves that are polynomial over ℚ
-- cannot exist in the sense of `no-linear-factorization` below.  This module proves the
-- arithmetic fact only: there is no a b c d ∈ ℚ with (ax+by)(cx+dy) = x²+y² for all x y.
-- It does not refute an asymptotic rank bound, and the pencil is split over ℚ(i), where it
-- is diagonalizable (`Tensor.PencilDiagonalizable`).
--
-- Proof.  The three evaluations (x,y) = (1,0), (0,1), (1,1) give ac = 1, bd = 1 and ad + bc = 0.
-- With q = bc this gives q² + 1 = bc·bc + ac·bd = bc(bc + ad) = 0, impossible as q² ≥ 0.
module Tensor.PencilObstruction where

open import Data.Rational.Base using (ℚ; 0ℚ; 1ℚ; _+_; _*_; -_)
open import Data.Rational.Properties using (nonNeg*nonNeg⇒nonNeg; nonPos*nonPos⇒nonNeg; ≤-total;
  nonNegative⁻¹; +-monoˡ-≤)
open import Data.Rational.Tactic.RingSolver using (solve-∀)
open import Data.Rational.Base using (_≤_; *≤*; NonNegative; NonPositive; nonNegative; nonPositive)
open import Data.Integer.Base using (+≤+)
open import Data.Sum.Base using (inj₁; inj₂)
open import Relation.Nullary using (¬_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst)

private
  sq-nonneg : ∀ q → 0ℚ ≤ q * q
  sq-nonneg q with ≤-total 0ℚ q
  ... | inj₁ 0≤q = nonNegative⁻¹ (q * q) {{nonNeg*nonNeg⇒nonNeg q {{nonNegative 0≤q}} q {{nonNegative 0≤q}}}}
  ... | inj₂ q≤0 = nonNegative⁻¹ (q * q) {{nonPos*nonPos⇒nonNeg q {{nonPositive q≤0}} q {{nonPositive q≤0}}}}

  ¬1≤0 : ¬ (1ℚ ≤ 0ℚ)
  ¬1≤0 (*≤* (+≤+ ()))

  -- No rational q has q² + 1 = 0.
  no-sqrt-minus-one : ∀ q → ¬ (q * q + 1ℚ ≡ 0ℚ)
  no-sqrt-minus-one q e = ¬1≤0 (subst (1ℚ ≤_) e (+-monoˡ-≤ 1ℚ (sq-nonneg q)))

  l₁ : ∀ a b c d → (a * 1ℚ + b * 0ℚ) * (c * 1ℚ + d * 0ℚ) ≡ a * c
  l₁ = solve-∀
  l₂ : ∀ a b c d → (a * 0ℚ + b * 1ℚ) * (c * 0ℚ + d * 1ℚ) ≡ b * d
  l₂ = solve-∀
  l₃ : ∀ a b c d → (a * 1ℚ + b * 1ℚ) * (c * 1ℚ + d * 1ℚ) ≡ (a * c + b * d) + (a * d + b * c)
  l₃ = solve-∀
  -- s = 0 from the sum: (ac + bd) + s = 2 and ac = bd = 1.
  l₄ : ∀ a b c d → (a * d + b * c) ≡ ((a * c + b * d) + (a * d + b * c)) + (- (a * c) + - (b * d))
  l₄ = solve-∀
  l₅ : ∀ a b c d → (b * c) * (b * c) + (a * c) * (b * d) ≡ (b * c) * (a * d + b * c)
  l₅ = solve-∀
  l₆ : ∀ q → q * 0ℚ ≡ 0ℚ
  l₆ = solve-∀

-- No rational factorization of x² + y² into two linear forms.
no-linear-factorization : ∀ a b c d → ¬ (∀ x y → (a * x + b * y) * (c * x + d * y) ≡ x * x + y * y)
no-linear-factorization a b c d h = no-sqrt-minus-one (b * c) (trans (cong (λ t → (b * c) * (b * c) + t) (sym one))
  (trans (l₅ a b c d) (trans (cong (λ t → (b * c) * t) s0) (l₆ (b * c)))))
  where
  ac : a * c ≡ 1ℚ
  ac = trans (sym (l₁ a b c d)) (h 1ℚ 0ℚ)
  bd : b * d ≡ 1ℚ
  bd = trans (sym (l₂ a b c d)) (h 0ℚ 1ℚ)
  tot : (a * c + b * d) + (a * d + b * c) ≡ 1ℚ + 1ℚ
  tot = trans (sym (l₃ a b c d)) (h 1ℚ 1ℚ)
  s0 : a * d + b * c ≡ 0ℚ
  s0 = trans (l₄ a b c d) (trans (cong₂ _+_ tot (cong₂ (λ u v → - u + - v) ac bd)) refl)
  one : (a * c) * (b * d) ≡ 1ℚ
  one = cong₂ _*_ ac bd
