{-# OPTIONS --safe --without-K #-}
-- Order duality of Harder–Narasimhan games.
--
-- Reversing the order on X (so ⊥ and ⊤ exchange roles), reversing the order of the payoff values and
-- transposing the payoff, μᵒᵖ a b = μ b a, exchanges the two players:
--   A's ceiling guarantee `AU` of the dual game is B's floor guarantee `BL` of the original, and
--   A's `AL` of the dual is B's `BU` of the original (and conversely).
-- The equivalences are logical (the witnesses are the same); they let every statement about A be
-- read as a statement about B (`Chen–Jeannin`, order duality of `PayoffFunction`).
module HN.GameDuality where

open import Level using (Level)
open import Data.Product.Base using (Σ; _×_; _,_)
open import Relation.Binary.Core using (Rel)
open import Relation.Binary.Bundles using (TotalOrder)
import Relation.Binary.Construct.Flip.EqAndOrd as Flip
open import Relation.Binary.PropositionalEquality using (_≡_)
import HN.Game as G

module _ {c ℓ₁ ℓ₂} (S : TotalOrder c ℓ₁ ℓ₂) {X : Set} (_<_ : Rel X Level.zero) (⊤ ⊥ : X)
         (μ : X → X → TotalOrder.Carrier S) where

  Sᵒᵖ : TotalOrder c ℓ₁ ℓ₂
  Sᵒᵖ = Flip.totalOrder S

  _>_ : Rel X Level.zero
  x > y = y < x

  μᵒᵖ : X → X → TotalOrder.Carrier S
  μᵒᵖ a b = μ b a

  module Orig = G.Payoff S _<_ ⊤ ⊥ μ
  module Dual = G.Payoff Sᵒᵖ _>_ ⊥ ⊤ μᵒᵖ

  AU-dual⇒BL : ∀ {s} → Dual.AU s → Orig.BL s
  AU-dual⇒BL (y , ⊥<y , all) = y , ⊥<y , all

  BL⇒AU-dual : ∀ {s} → Orig.BL s → Dual.AU s
  BL⇒AU-dual (y , ⊥<y , all) = y , ⊥<y , all

  AL-dual⇒BU : ∀ {s} → Dual.AL s → Orig.BU s
  AL-dual⇒BU al y ⊥<y with al y ⊥<y
  ... | u , u<y , s≤ = u , u<y , s≤

  BU⇒AL-dual : ∀ {s} → Orig.BU s → Dual.AL s
  BU⇒AL-dual bu y ⊥<y with bu y ⊥<y
  ... | u , u<y , ≤s = u , u<y , ≤s
