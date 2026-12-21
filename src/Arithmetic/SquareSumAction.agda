{-# OPTIONS --safe --without-K #-}
-- Selecting one node in a packed index sum.
--
-- An index p : Fin (q · L) splits as (h , i) = remQuot L p, inverse to combine.
-- Over a commutative semiring, for every f : Fin q → Fin L → Carrier and every h₀ : Fin q,
--   Σ_p δ(h₀ , h(p)) · f(h(p) , i(p)) ≈ Σ_i f(h₀ , i)          (`node-sum`).
-- The split is Matrix.Kronecker.sum-combine. The factor δ(h₀ , h) is Matrix.Base.delta-left.
-- The same splitting selects one vertex label in the five-site action of T. Eto,
-- The Integers We Thought We Knew, v1, Theorem 7.8, pp. 33–34,
-- https://hexagonmath.org/pdf/2612.04265v1#page=33 .
-- This is that index sum, not the contraction of the five matrices.
open import Algebra.Bundles using (CommutativeSemiring)
module Arithmetic.SquareSumAction {c ℓ} (R : CommutativeSemiring c ℓ) where

open CommutativeSemiring R
open import Data.Nat.Base using (ℕ) renaming (_*_ to _×ₙ_)
open import Data.Fin.Base using (Fin; combine; remQuot)
open import Data.Fin.Properties using (remQuot-combine)
open import Data.Product.Base using (_×_; proj₁; proj₂)
import Relation.Binary.PropositionalEquality as Eq
open import Matrix.Kronecker R using (sum-combine)
open import Matrix.Base semiring using (I; sum; sum-cong-≋; delta-left; *-distribˡ-sum)

-- h(p) and i(p). The argument q of remQuot is not recovered from the product q · L.
outer : ∀ {q} (L : ℕ) → Fin (q ×ₙ L) → Fin q
outer {q} L p = proj₁ (remQuot {q} L p)

inner : ∀ {q} (L : ℕ) → Fin (q ×ₙ L) → Fin L
inner {q} L p = proj₂ (remQuot {q} L p)

-- δ(h₀ , h(p)) · f(h(p) , i(p)).
packed : ∀ {q L} → Fin q → (Fin q → Fin L → Carrier) → Fin (q ×ₙ L) → Carrier
packed {q} {L} h₀ f p =
  I h₀ (outer {q} L p) * f (outer {q} L p) (inner {q} L p)

-- The delta keeps only the summand at h₀.
node-sum : ∀ {q L} (h₀ : Fin q) (f : Fin q → Fin L → Carrier) →
  sum (packed h₀ f) ≈ sum (f h₀)
node-sum {q} {L} h₀ f =
  trans (sum-combine q {L} (packed h₀ f))
  (trans (sum-cong-≋ {q} (λ h →
           trans (sum-cong-≋ {L} (λ i → on-combine h i))
                 (sym (*-distribˡ-sum {L} (I h₀ h) (f h)))))
        (delta-left h₀ (λ h → sum (f h))))
  where
  on-combine : ∀ h i → packed h₀ f (combine h i) ≈ I h₀ h * f h i
  on-combine h i = reflexive (Eq.cong
    (λ (p : Fin q × Fin L) → I h₀ (proj₁ p) * f (proj₁ p) (proj₂ p))
    (remQuot-combine {n = q} {k = L} h i))
