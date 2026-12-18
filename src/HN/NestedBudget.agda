{-# OPTIONS --safe --without-K #-}
-- The comparable-pair rank budget of a nested-lattice defect, and the perturbation it licenses.
--
-- For a nested pair L ⊆ L′ the defect Δ(S) = val(L′∧S) − val(L∧S) = length((L′∩S)/(L∩S)) is monotone and
-- 1-Lipschitz for the rank on comparable pairs (`Δ-Lip`): both Δ T − Δ S ≤ val T − val S (`Δ-lip`) and
-- Δ S − Δ T ≤ 0 ≤ val T − val S (`Δ-mono` with monotonicity of val). Scaling gives budget w for w·Δ
-- (`weighted-Lip`), so a degree perturbed by w·Δ satisfies the hypothesis of
-- `HN.StabilityFlags…perturbation-bound` with Bd = w, and `HN.PerturbationBound` applies unchanged.
-- `HN.LengthBudget` is the case L = ⊥: there Δ(S) = val(L′∧S) (`HN.NestedLength.Δ-bot`), so this module
-- generalises its `lip-defect` from a single sublattice to an arbitrary comparable pair. The budget is 1
-- for the pair, not length(L′/L); that bounds Δ itself (`Δ-bound`), which is a different statement.
open import Relation.Binary.Lattice.Bundles using (Lattice)
module HN.NestedBudget {c ℓ₁ ℓ₂} (L : Lattice c ℓ₁ ℓ₂) where

open Lattice L renaming (Carrier to A)
open import Data.Nat.Base using (ℕ)
open import Data.Integer.Base using (ℤ; +_; _+_; _-_; _*_; 0ℤ) renaming (_≤_ to _≤ᶻ_)
import Data.Integer.Properties as ZP
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality as PE using (_≡_)
open import Lattice.Valued L using (Valuation; module Valuation)
open import HN.PerturbationBound L using (module Pairs)
open import HN.PerturbationBudget L using (module Budget)
import HN.NestedLength L as NL

module Core (V : Valuation) (Lo Lp : A) (Lo≤Lp : Lo ≤ Lp) where
  open Valuation V
  open NL.Nested V Lo Lp Lo≤Lp using (Δ; Δ-mono; Δ-nonneg; Δ-lip; Δ-bound)
  open Budget V using (Lip; lip-scale; lip-budget)

  -- Rank budget 1 on comparable pairs.
  Δ-Lip : Lip Δ (+ 1)
  Δ-Lip {x} {y} x≤y = up , down
    where
    rank≥ : 0ℤ ≤ᶻ + val y - + val x
    rank≥ = ZP.i≤j⇒0≤j-i (Data.Integer.Base.+≤+ (val-mono x≤y))
      where import Data.Integer.Base
    up : Δ y - Δ x ≤ᶻ (+ 1) * (+ val y - + val x)
    up = ZP.≤-trans (Δ-lip x≤y) (ZP.≤-reflexive (PE.sym (ZP.*-identityˡ (+ val y - + val x))))
    down : Δ x - Δ y ≤ᶻ (+ 1) * (+ val y - + val x)
    down = ZP.≤-trans (ZP.i≤j⇒i-j≤0 (Δ-mono x≤y)) (ZP.≤-trans rank≥ (ZP.≤-reflexive (PE.sym (ZP.*-identityˡ (+ val y - + val x)))))

  -- Weighting by w scales the budget to w.
  weighted-Lip : ∀ w → Lip (λ x → + w * Δ x) (+ w)
  weighted-Lip w = lip-budget {Δ = λ x → + w * Δ x} {B = + w * + 1} {B′ = + w} (ZP.*-identityʳ (+ w)) (lip-scale w Δ-Lip)

  -- The defect itself is bounded by the length of the quotient, a separate statement from the budget.
  weighted-range : ∀ w x → (0ℤ ≤ᶻ + w * Δ x) × (+ w * Δ x ≤ᶻ + w * (+ val Lp - + val Lo))
  weighted-range w x = low , high
    where
    open import Data.Integer.Base using (nonNegative; +≤+)
    open import Data.Nat.Base using (z≤n)
    instance _ = nonNegative {+ w} (+≤+ z≤n)
    low : 0ℤ ≤ᶻ + w * Δ x
    low = PE.subst (_≤ᶻ + w * Δ x) (ZP.*-zeroʳ (+ w)) (ZP.*-monoˡ-≤-nonNeg (+ w) (Δ-nonneg x))
    high : + w * Δ x ≤ᶻ + w * (+ val Lp - + val Lo)
    high = ZP.*-monoˡ-≤-nonNeg (+ w) (Δ-bound x)
