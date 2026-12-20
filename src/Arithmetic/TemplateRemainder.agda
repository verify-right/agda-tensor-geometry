{-# OPTIONS --safe --without-K #-}
-- A "template plus error" decomposition X = Z + G + L of an integer, where Z is read as the ordinary
-- (template) part, G as a high error of arbitrary size, and L as a low error of bounded size. If the
-- *total* X is bounded, ∣X∣ ≤ M, and the low error is bounded, ∣L∣ ≤ e, then the remaining template-plus-
-- high-error part Z + G is bounded by M + e, with no bound on G or Z individually:
--     Z + G = X − L,  so  ∣Z + G∣ = ∣X − L∣ ≤ ∣X∣ + ∣L∣ ≤ M + e
-- by the integer triangle inequality (`Data.Integer.Properties.∣i-j∣≤∣i∣+∣j∣`). This is the single-factor
-- case of the budget bookkeeping used throughout this directory's `Split`-style decompositions (compare
-- `Arithmetic.SplitLeft`, `Arithmetic.DenominatorLoss`), specialized to plain integers rather than
-- matrices.
--
-- For n independent factors Xᵢ = Zᵢ + Gᵢ + Lᵢ, each with its own total bound Mᵢ and low-error bound eᵢ,
-- the single-factor bound combines with ∣∏xᵢ∣ = ∏∣xᵢ∣ (`Arithmetic.HeightCalculus.bound-*`, applied
-- repeatedly down a list) to give
--     ∣∏ (Zᵢ + Gᵢ)∣ ≤ ∏ (Mᵢ + eᵢ).
-- This per-factor statement is the mathematically correct general form: nothing forces the bounds Mᵢ, eᵢ
-- to agree across factors. The queue's (M + e)ⁿ is the special case Mᵢ = M, eᵢ = e for every i, where the
-- product of n equal terms Mᵢ + eᵢ collapses to the nth power (M + e)ⁿ (`uniform-product-bound` below).
module Arithmetic.TemplateRemainder where

open import Data.List.Base using (List; []; _∷_; foldr; length)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.Nat.Base as ℕ using (ℕ; _+_; _*_; _^_)
import Data.Nat.Properties as NP
open import Data.Integer.Base using (ℤ; +_; ∣_∣; _-_) renaming (_+_ to _+ᶻ_; _*_ to _*ᶻ_)
import Data.Integer.Properties as ZP
open import Data.Integer.Tactic.RingSolver using (solve-∀)
open import Data.Product.Base using (_×_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality as PE using (_≡_)

open import Arithmetic.HeightCalculus using (Bound; bound-*)

------------------------------------------------------------------------
-- Single factor: X = Z + G + L, ∣X∣ ≤ M, ∣L∣ ≤ e  ⟹  ∣Z + G∣ ≤ M + e.

private
  -- (Z + G + L) − L ≡ Z + G, so the remainder is exactly X − L.
  remainder-eq : ∀ z g l → (z +ᶻ g +ᶻ l) - l ≡ z +ᶻ g
  remainder-eq = solve-∀

remainder-bound : ∀ {Z G L M e} → Bound M (Z +ᶻ G +ᶻ L) → Bound e L → Bound (M + e) (Z +ᶻ G)
remainder-bound {Z} {G} {L} {M} {e} boundX boundL =
  PE.subst (Bound (M + e)) (remainder-eq Z G L)
    (NP.≤-trans (ZP.∣i-j∣≤∣i∣+∣j∣ (Z +ᶻ G +ᶻ L) L) (NP.+-mono-≤ boundX boundL))

------------------------------------------------------------------------
-- n factors, each with its own total and low-error bound.

-- One decomposed factor Xᵢ = Zᵢ + Gᵢ + Lᵢ together with its certificates ∣Xᵢ∣ ≤ Mᵢ, ∣Lᵢ∣ ≤ eᵢ. Gᵢ has no
-- bound of its own; only the total Xᵢ = Zᵢ + Gᵢ + Lᵢ and the low error Lᵢ are constrained, as the queue
-- entry requires ("G can have arbitrary magnitude").
record Factor : Set where
  field
    Z G L : ℤ
    M e   : ℕ
    boundX : Bound M (Z +ᶻ G +ᶻ L)
    boundL : Bound e L

-- The product of the remainders Zᵢ + Gᵢ, and the product of the matching capacities Mᵢ + eᵢ.
template : List Factor → ℤ
template = foldr (λ f acc → (Factor.Z f +ᶻ Factor.G f) *ᶻ acc) (+ 1)

capacity : List Factor → ℕ
capacity = foldr (λ f acc → (Factor.M f + Factor.e f) * acc) 1

-- ∣∏(Zᵢ + Gᵢ)∣ ≤ ∏(Mᵢ + eᵢ): combine the single-factor bound on each Zᵢ + Gᵢ with
-- `Arithmetic.HeightCalculus.bound-*`, down the list.
product-bound : ∀ fs → Bound (capacity fs) (template fs)
product-bound [] = NP.≤-refl
product-bound (f ∷ fs) =
  bound-* (Factor.Z f +ᶻ Factor.G f) (template fs)
    (remainder-bound {Z = Factor.Z f} {G = Factor.G f} {L = Factor.L f} (Factor.boundX f) (Factor.boundL f))
    (product-bound fs)

------------------------------------------------------------------------
-- Specialization: a single shared M, e across all n factors gives the queue's (M + e)ⁿ.

-- If every factor in the list shares the same total bound M and low-error bound e, the capacity product
-- collapses to the nth power (M + e)ⁿ, n = length of the list.
uniform-capacity : ∀ {M e} (fs : List Factor) →
  All (λ f → Factor.M f ≡ M × Factor.e f ≡ e) fs → capacity fs ≡ (M + e) ^ length fs
uniform-capacity [] [] = PE.refl
uniform-capacity {M} {e} (f ∷ fs) (fe ∷ u)
  rewrite proj₁ fe | proj₂ fe | uniform-capacity fs u = PE.refl

-- The queue's statement: with a single shared M, e over n factors, ∣∏(Zᵢ + Gᵢ)∣ ≤ (M + e)ⁿ.
uniform-product-bound : ∀ {M e} {fs : List Factor} →
  All (λ f → Factor.M f ≡ M × Factor.e f ≡ e) fs → Bound ((M + e) ^ length fs) (template fs)
uniform-product-bound {M} {e} {fs} u =
  PE.subst (λ b → Bound b (template fs)) (uniform-capacity fs u) (product-bound fs)
