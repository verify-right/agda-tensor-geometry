{-# OPTIONS --safe --without-K #-}
-- The Euclidean content of the crossing estimate: one parallelogram identity.
--
-- For unit vectors u, v in the plane and weights t, s over ℚ,
--
--   ‖t·u + s·v‖² + ‖t·u − s·v‖² = 2 (t² + s²)         (parallelogram law)
--
-- so the larger of the two squared norms is at least t² + s². The statement
-- is squared, so no square root is taken; `Arithmetic.EuclidLength.IsLength`
-- turns it into the root form max(‖t u + s v‖, ‖t u − s v‖) ≥ √(t²+s²).
--
-- Signatures:
--   parallelogram-unit : norm² u ≡ 1 → norm² v ≡ 1 →
--     norm² (comb t u s v) + norm² (comb t u (- s) v) ≡ 2ℚ * (t*t + s*s)
--   crossing-max       : norm² u ≡ 1 → norm² v ≡ 1 →
--     t*t + s*s ≤ norm² (comb t u s v) ⊎ t*t + s*s ≤ norm² (comb t u (- s) v)
--
-- Scope: purely Euclidean in dimension 2; no tensors, no spectral input.
-- Reference: Zhu et al. condition (2.4) specialised to a crossing, as in the
-- reviewed spectral-plane report, §1.3. Parallelogram law: any inner-product
-- space text (e.g. Wikipedia "Parallelogram law"). The ε-optimisation of §1.4
-- is not formalised; the sharp spectral lower bound is not claimed here.
module Arithmetic.CrossingGeometry where

open import Arithmetic.ConvexSplit using (Point)
open import Arithmetic.EuclidLength using (norm²)
open import Data.Product.Base using (_,_)
open import Data.Rational.Base using (ℚ; 0ℚ; 1ℚ; _+_; _-_; _*_; -_; _≤_)
import Data.Rational.Properties as Q
open import Data.Rational.Tactic.RingSolver using (solve-∀)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong₂; trans; sym)

2ℚ : ℚ
2ℚ = 1ℚ + 1ℚ

-- t·u + s·v
comb : ℚ → Point → ℚ → Point → Point
comb t (u₁ , u₂) s (v₁ , v₂) = (t * u₁ + s * v₁ , t * u₂ + s * v₂)

parallelogram-unit : ∀ {u v : Point} t s → norm² u ≡ 1ℚ → norm² v ≡ 1ℚ →
  norm² (comb t u s v) + norm² (comb t u (- s) v) ≡ 2ℚ * (t * t + s * s)
parallelogram-unit {u₁ , u₂} {v₁ , v₂} t s hu hv =
  trans (id-poly t s u₁ u₂ v₁ v₂)
        (trans (cong₂ _+_ (cong₂ _*_ (refl' {2ℚ * (t * t)}) hu') (cong₂ _*_ (refl' {2ℚ * (s * s)}) hv')) (fin t s))
  where
    refl' : ∀ {x : ℚ} → x ≡ x
    refl' = refl
    hu' : u₁ * u₁ + u₂ * u₂ ≡ 1ℚ
    hu' = hu
    hv' : v₁ * v₁ + v₂ * v₂ ≡ 1ℚ
    hv' = hv
    -- the sum of squared norms, before using unit length
    id-poly : ∀ t s u₁ u₂ v₁ v₂ →
      ((t * u₁ + s * v₁) * (t * u₁ + s * v₁) + (t * u₂ + s * v₂) * (t * u₂ + s * v₂))
      + ((t * u₁ + (- s) * v₁) * (t * u₁ + (- s) * v₁) + (t * u₂ + (- s) * v₂) * (t * u₂ + (- s) * v₂))
        ≡ (2ℚ * (t * t)) * (u₁ * u₁ + u₂ * u₂) + (2ℚ * (s * s)) * (v₁ * v₁ + v₂ * v₂)
    id-poly = solve-∀
    fin : ∀ t s → 2ℚ * (t * t) * 1ℚ + 2ℚ * (s * s) * 1ℚ ≡ 2ℚ * (t * t + s * s)
    fin = solve-∀

crossing-max : ∀ {u v : Point} t s → norm² u ≡ 1ℚ → norm² v ≡ 1ℚ →
  (t * t + s * s ≤ norm² (comb t u s v)) ⊎ (t * t + s * s ≤ norm² (comb t u (- s) v))
crossing-max {u} {v} t s hu hv = go (Q.≤-total m A)
  where
    A B : ℚ
    A = norm² (comb t u s v)
    B = norm² (comb t u (- s) v)
    m : ℚ
    m = t * t + s * s
    sumAB : A + B ≡ m + m
    sumAB = trans (parallelogram-unit {u} {v} t s hu hv) (two-m t s)
      where two-m : ∀ t s → 2ℚ * (t * t + s * s) ≡ (t * t + s * s) + (t * t + s * s)
            two-m = solve-∀
    go : (m ≤ A) ⊎ (A ≤ m) → (m ≤ A) ⊎ (m ≤ B)
    go (inj₁ h) = inj₁ h
    go (inj₂ h) = inj₂ (cancel (Q.≤-trans (Q.≤-reflexive (sym sumAB)) (Q.+-monoˡ-≤ B h)))
      where
        -- m + m ≤ m + B  gives  m ≤ B, by adding − m on the left.
        cancel : m + m ≤ m + B → m ≤ B
        cancel k = Q.≤-trans (Q.≤-reflexive (e₁ m)) (Q.≤-trans (Q.+-monoʳ-≤ (- m) k) (Q.≤-reflexive (e₂ m B)))
          where
            e₁ : ∀ m → m ≡ (- m) + (m + m)
            e₁ = solve-∀
            e₂ : ∀ m B → (- m) + (m + B) ≡ B
            e₂ = solve-∀
