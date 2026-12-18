{-# OPTIONS --safe --without-K #-}
-- Rank-budgeted maps: resource profiles whose error factor is a certified rank factor.
--
-- A `Budgeted` map is a monotone f : A → A on a valued lattice together with a resource `Profile`
-- (`Algebra.ResourceComposition`) whose `lip` component bounds how f stretches rank differences on
-- comparable pairs: val(f y) − val(f x) ≤ lip · (val y − val x). Then
--     `_>>>_`          composition multiplies the factors in the order that `Profile._∙_` does, so the
--                      composite is again budgeted with profile p ∙ q and `lip (p ∙ q) = lip q · lip p`;
--     `transport-lip`  a budget B on a degree Δ moves along the map to B · lip: the law of
--                      `HN.AdjunctionDefect.Transport`, with the factor read from the profile;
-- This ties the two uses of one multiplicative law: error amplification in `Algebra.CertifiedChain.chain-lip`
-- and perturbation budgets in `HN.NestedBudget`, `HN.NestedPerturbation`. Scope: the profile is attached
-- accounting; that a given map really stretches rank by at most `lip` is the hypothesis `rank` of `Budgeted`.
open import Relation.Binary.Lattice.Bundles using (Lattice)
module HN.BudgetedMap {c ℓ₁ ℓ₂} (L : Lattice c ℓ₁ ℓ₂) where

open Lattice L renaming (Carrier to A)
open import Level using (_⊔_)
open import Data.Nat.Base using (ℕ) renaming (_*_ to _*ₙ_)
open import Data.Integer.Base using (ℤ; +_; _-_; _*_; 0ℤ; +≤+; nonNegative) renaming (_≤_ to _≤ᶻ_)
import Data.Integer.Properties as ZP
open import Data.List.Base using (List; []; _∷_; product; map)
open import Relation.Binary.PropositionalEquality as PE using (_≡_)
open import Lattice.Valued L using (Valuation; module Valuation)
open import HN.PerturbationBudget L using (module Budget)
import HN.AdjunctionDefect L as AD
open import Algebra.ResourceComposition using (Profile; _∙_; lip)

module Core (V : Valuation) where
  open Valuation V
  open Budget V using (Lip)

  record Budgeted : Set (c ⊔ ℓ₂) where
    field
      fun     : A → A
      mono    : ∀ {x y} → x ≤ y → fun x ≤ fun y
      profile : Profile
      rank    : ∀ {x y} → x ≤ y → + val (fun y) - + val (fun x) ≤ᶻ + lip profile * (+ val y - + val x)

  open Budgeted public

  infixr 5 _>>>_
  _>>>_ : Budgeted → Budgeted → Budgeted
  f >>> g = record
    { fun = λ x → fun g (fun f x)
    ; mono = λ x≤y → mono g (mono f x≤y)
    ; profile = profile f ∙ profile g
    ; rank = λ {x} {y} x≤y → ZP.≤-trans (rank g (mono f x≤y)) (step x≤y)
    }
    where
    step : ∀ {x y} → x ≤ y → + lip (profile g) * (+ val (fun f y) - + val (fun f x)) ≤ᶻ + (lip (profile g) *ₙ lip (profile f)) * (+ val y - + val x)
    step {x} {y} x≤y = ZP.≤-trans (ZP.*-monoˡ-≤-nonNeg (+ lip (profile g)) (rank f x≤y)) (ZP.≤-reflexive eq)
      where
      T = + val y - + val x
      eq : + lip (profile g) * (+ lip (profile f) * T) ≡ + (lip (profile g) *ₙ lip (profile f)) * T
      eq = PE.sym (PE.trans (PE.cong (_* T) (ZP.pos-* (lip (profile g)) (lip (profile f)))) (ZP.*-assoc (+ lip (profile g)) (+ lip (profile f)) T))

  -- A budget on Δ moves along a budgeted map, with the factor taken from its profile.
  transport-lip : ∀ (f : Budgeted) (Δ : A → ℤ) (B : ℤ) → 0ℤ ≤ᶻ B → Lip Δ B → Lip (λ x → Δ (fun f x)) (B * + lip (profile f))
  transport-lip f Δ B 0≤B l = AD.Transport.transport V (fun f) (+ lip (profile f)) B 0≤B (mono f) (rank f) {Δ} l
