{-# OPTIONS --safe --without-K #-}
-- Contractions as budget-1 transport.
--
-- `HN.BudgetedMap` attaches to a monotone map f a natural factor `lip (profile f)` with
--     val (f y) − val (f x) ≤ lip · (val y − val x)        for x ≤ y.
-- Taking lip = 1 is the contraction case: f does not stretch rank differences, and a budget B on a degree Δ
-- transports along f to B · 1 = B.
--
-- What matches. Composition multiplies factors, `lip (p ∙ q) = lip q · lip p`, so budget-1 maps compose to
-- budget-1 maps (`unit-lip->>>`), the counterpart of `Arithmetic.OperatorHeight.contraction-∘` (heights add, so
-- height ≤ 0 is closed under composition).
--
-- What does not match. The profile factor is a natural number and is the multiplicative size ‖f‖ = exp h(f) of an
-- *integral* amplification. A contraction of height h < 0 has factor exp h < 1, which no natural number
-- represents, and a zero map (height −∞) would need factor 0, which also destroys the information that composites
-- with it are zero. So `Budgeted` records "‖f‖ ≤ lip" for lip ≥ 1; the sharp statement for negative heights lives in
-- `Arithmetic.OperatorHeight`, not here. The bridge below is therefore limited to lip = 1, i.e. to the statement
-- "h(f) ≤ 0 as certified by the budget 1".
open import Relation.Binary.Lattice.Bundles using (Lattice)
module Arithmetic.OperatorHeightBudget {c ℓ₁ ℓ₂} (L : Lattice c ℓ₁ ℓ₂) where

open Lattice L renaming (Carrier to A)
open import Data.Nat.Base using (ℕ) renaming (_*_ to _*ₙ_)
open import Data.Integer.Base using (ℤ; +_; _*_; 0ℤ) renaming (_≤_ to _≤ᶻ_)
import Data.Integer.Properties as ZP
open import Relation.Binary.PropositionalEquality as PE using (_≡_)
open import Lattice.Valued L using (Valuation)
open import HN.PerturbationBudget L using (module Budget)
open import Algebra.ResourceComposition using (lip)
open import HN.BudgetedMap L using (module Core)

module _ (V : Valuation) where
  open Core V
  open Budget V using (Lip)

  -- Budget-1 maps.
  UnitBudget : Budgeted → Set
  UnitBudget f = lip (profile f) ≡ 1

  -- Closed under composition: 1 · 1 = 1.
  unit-lip->>> : ∀ {f g} → UnitBudget f → UnitBudget g → UnitBudget (f >>> g)
  unit-lip->>> {f} {g} uf ug = PE.trans (PE.cong₂ _*ₙ_ ug uf) PE.refl

  -- A budget B on Δ transports along a budget-1 map unchanged (up to the factor B · 1 = B).
  transport-unit : ∀ {f} → UnitBudget f → (Δ : A → ℤ) (B : ℤ) → 0ℤ ≤ᶻ B → Lip Δ B → Lip (λ x → Δ (fun f x)) (B * + 1)
  transport-unit {f} u Δ B 0≤B l = PE.subst (λ k → Lip (λ x → Δ (fun f x)) (B * + k)) u (transport-lip f Δ B 0≤B l)
