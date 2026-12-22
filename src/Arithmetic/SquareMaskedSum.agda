{-# OPTIONS --safe --without-K #-}
-- One fibre of a packed index sum, when the other fibres are zero.
--
-- An index p : Fin (q · L) splits as (h , i) = remQuot L p, inverse to combine.
-- Over a commutative semiring, if G (combine h i) ≈ 0# whenever h ≢ h₀, then
--   Σ_p G p ≈ Σ_i G (combine h₀ i)                         (`masked-sum`).
-- Set f h i = G (combine h i). Off h₀, SquareStar.I-off and the hypothesis
-- make both sides of δ(h₀ , h) · f h i zero. On h₀, SquareStar.I-diag supplies
-- the factor 1#. Matrix.Kronecker.sum-combine and remQuot-combine identify
-- Σ G with the packed sum, and SquareSumAction.node-sum collapses the delta.
-- When L is zero both sides are the empty sum.
-- This is the fibre selection used for a row of Eto, Theorem 7.8,
-- https://hexagonmath.org/pdf/2612.04265v1#page=33 .
-- SquareSumAction.node-sum is the special case in which the summand still carries the delta.
open import Algebra.Bundles using (CommutativeSemiring)
module Arithmetic.SquareMaskedSum {c ℓ} (R : CommutativeSemiring c ℓ) where

open CommutativeSemiring R
  using (Carrier; _≈_; _*_; 0#; refl; sym; trans; reflexive; *-congʳ; *-identityˡ; zeroˡ; semiring)
open import Data.Nat.Base using (ℕ) renaming (_*_ to _×ₙ_)
open import Data.Fin.Base using (Fin; combine)
open import Data.Fin.Properties using (_≟_; remQuot-combine)
open import Data.Product.Base using (_×_; proj₁; proj₂)
open import Relation.Nullary.Decidable.Core using (Dec; yes; no)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; _≢_; cong)
  renaming (sym to ≡-sym)
open import Matrix.Kronecker R using (sum-combine)
open import Matrix.Base semiring using (I; sum; sum-cong-≋)
open import Arithmetic.SquareStar semiring using (I-diag; I-off)
open import Arithmetic.SquareSumAction R using (packed; node-sum)

-- Σ G equals the sum along the fibre over h₀.
masked-sum : ∀ {q L} (h₀ : Fin q) (G : Fin (q ×ₙ L) → Carrier) →
  (∀ (h : Fin q) (i : Fin L) → h ≢ h₀ → G (combine h i) ≈ 0#) →
  sum G ≈ sum (λ i → G (combine h₀ i))
masked-sum {q} {L} h₀ G off =
  trans (trans (sum-combine q {L} G) split)
        (trans (sym (sum-combine q {L} (packed h₀ f)))
               (trans (node-sum h₀ f) fibre))
  where
  f : Fin q → Fin L → Carrier
  f = λ h i → G (combine h i)

  at-combine : ∀ h i → packed h₀ f (combine h i) ≈ I h₀ h * f h i
  at-combine h i = reflexive (cong
    (λ (p : Fin q × Fin L) → I h₀ (proj₁ p) * f (proj₁ p) (proj₂ p))
    (remQuot-combine {n = q} {k = L} h i))

  -- Off h₀ both sides are 0#. On h₀ the identity factor is 1#.
  scale-dec : ∀ h i → Dec (h ≡ h₀) → G (combine h i) ≈ I h₀ h * f h i
  scale-dec h i (yes eq) =
    trans (sym (*-identityˡ (f h i)))
          (*-congʳ (sym (trans (reflexive (cong (I h₀) eq)) (I-diag h₀))))
  scale-dec h i (no ne) =
    trans (off h i ne)
          (sym (trans (*-congʳ (I-off (λ e → ne (≡-sym e)))) (zeroˡ (f h i))))

  scale : ∀ h i → G (combine h i) ≈ I h₀ h * f h i
  scale h i = scale-dec h i (h ≟ h₀)

  on-fibre : ∀ h i → G (combine h i) ≈ packed h₀ f (combine h i)
  on-fibre h i = trans (scale h i) (sym (at-combine h i))

  split : sum {q} (λ h → sum {L} (λ i → G (combine h i)))
        ≈ sum {q} (λ h → sum {L} (λ i → packed h₀ f (combine h i)))
  split = sum-cong-≋ {q} (λ h → sum-cong-≋ {L} (λ i → on-fibre h i))

  fibre : sum (f h₀) ≈ sum (λ i → G (combine h₀ i))
  fibre = sum-cong-≋ {L} (λ i → refl)
