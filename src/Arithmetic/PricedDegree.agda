{-# OPTIONS --safe --without-K #-}
-- Eto, Theorem A.11(a), choosing the same split for both routes.
-- https://hexagonmath.org/pdf/2612.04265v1#page=47
open import Algebra.Bundles using (CommutativeMonoid; CommutativeRing)
open import Data.Nat.Base using (ℕ; suc; _<_; s≤s; z≤n)
open import Data.Sum.Base using (_⊎_)
module Arithmetic.PricedDegree {c e o} (M : CommutativeMonoid c e)
  (let open CommutativeMonoid M)
  (_≤_ : Carrier → Carrier → Set o)
  (ref : ∀ {x y} → x ≈ y → x ≤ y)
  (chain : ∀ {x y z} → x ≤ y → y ≤ z → x ≤ z)
  (mono : ∀ {x y u v} → x ≤ y → u ≤ v → (x ∙ u) ≤ (y ∙ v))
  (L : ℕ → Carrier) (unit : L 1 ≈ ε)
  (slack : Carrier) (nonneg : ε ≤ slack)
  (compare : ∀ x y → (x ≤ (y ∙ slack)) ⊎ (y ≤ (x ∙ slack)))
  (p q : Carrier) (modes : ℕ → ℕ)
  where

open import Algebra.Properties.CommutativeMonoid.Mult M using (_×_; ×-distrib-+)
open import Arithmetic.DegreePrice using (module Costs)
open import Arithmetic.LinearOverhead M _≤_ ref chain mono using (Archimedean)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (Σ; _,_; proj₁; proj₂) renaming (_×_ to _×ₚ_)
open import Relation.Nullary using (¬_)
open import Arithmetic.FermionBasis using (Basis)
import Arithmetic.CornerRoute as Routes

-- Index i stands for power i+1. Q i is its number of modes, expressed
-- as a successor twice so that an interior degree always exists.
Q : ℕ → ℕ
Q i = suc (suc (modes i))

P R : ℕ → Carrier
P i = suc i × p
R i = suc i × q

module Powers (forward : ∀ i → P i ≤ (R i ∙ L (Q i)))
  (backward : ∀ i → R i ≤ (P i ∙ L (Q i))) where

  private
    module C = Costs M _≤_ ref chain mono
    module E (i : ℕ) = C.Exterior (modes i) L unit (P i) (R i) slack nonneg compare
    selected = λ i → E.routes i (forward i) (backward i)

  degree : ℕ → ℕ
  degree i = suc (proj₁ (selected i))

  interior : ∀ i → degree i < Q i
  interior i = proj₁ (proj₂ (selected i))

  module Witness {r s} (K : CommutativeRing r s) where
    open CommutativeRing K using () renaming (Carrier to Scalar; _≈_ to _∼_; 0# to null)
    open import Arithmetic.FermionSplit K using (module Grade)
    open import Arithmetic.FermionSplitWitness K using (nonzero)

    split : ∀ i (u : Fin (Q i) → Scalar) j → ¬ (u j ∼ null) →
      (Σ (Basis (Q i) (degree i)) λ y → ¬ (Grade.A (Q i) (degree i) u j y y ∼ null)) ×ₚ
      (Σ (Basis (Q i) (degree i)) λ z → ¬ (Grade.B (Q i) (degree i) u j z z ∼ null))
    split i = nonzero (s≤s z≤n) (interior i)

  lower centre upper baseline : ℕ → Carrier
  lower i = E.W i (proj₁ (selected i))
  centre i = E.W i (degree i)
  upper i = E.W i (suc (degree i))
  baseline i = centre i ∙ centre i

  -- For one moving leg use twice the two route prices. For the mixed
  -- corners use twice the sum of each route's two mixed prices, with
  -- L already doubled and p,q the original row sums.
  module Bounds (a b : ℕ → Carrier)
    (rawA : ∀ i → a i ≤ ((R i ∙ centre i) ∙ (R i ∙ upper i)))
    (rawB : ∀ i → b i ≤ ((P i ∙ centre i) ∙ (P i ∙ lower i))) where

    private
      adjust : ∀ i → (((P i ∙ R i) ∙ baseline i) ∙ slack) ≤
        (((suc i × (p ∙ q)) ∙ baseline i) ∙ slack)
      adjust i = ref (∙-cong (∙-cong (sym (×-distrib-+ p q (suc i))) refl) refl)

    left : ∀ i → a i ≤ (((suc i × (p ∙ q)) ∙ baseline i) ∙ slack)
    left i = chain (proj₁ (proj₂ (proj₂ (selected i))) (a i) (rawA i)) (adjust i)

    right : ∀ i → b i ≤ (((suc i × (p ∙ q)) ∙ baseline i) ∙ slack)
    right i = chain (proj₂ (proj₂ (proj₂ (selected i))) (b i) (rawB i)) (adjust i)

    single : (cancel : ∀ x y d → (x ∙ d) ≤ (y ∙ d) → x ≤ y) →
      (join : Carrier → Carrier → Carrier) →
      (∀ a b z → a ≤ z → b ≤ z → join a b ≤ z) →
      Archimedean → ∀ mid penalty →
      (∀ i → ((suc i × (mid ∙ mid)) ∙ baseline i) ≤ (join (a i) (b i) ∙ penalty)) →
      (mid ∙ mid) ≤ (p ∙ q)
    single cancel join lub arch mid penalty sum =
      Routes.Sum.single M _≤_ ref chain mono cancel join lub arch
        (mid ∙ mid) (p ∙ q) slack penalty baseline a b sum left right
