{-# OPTIONS --safe --without-K #-}
-- Transport of rank-Lipschitz budgets along monotone maps and (quantitative) Galois connections.
--
-- Let F : L₁ → L₂ be monotone and α-rank-Lipschitz:
--     val₂ (F y) − val₂ (F x) ≤ α·(val₁ y − val₁ x)     for x ≤ y.
-- If Δ : L₂ → ℤ has budget B ≥ 0 (`HN.PerturbationBound.Pairs.Lip`), then Δ ∘ F has budget B·α.
-- For a left adjoint F ⊣ G the counit F (G y) ≤ y has rank defect val₂ y − val₂ (F (G y)); if the defect is
-- at most ε, then |Δ y − Δ (F (G y))| ≤ B·ε. The adjunction contributes only the counit inequality;
-- the budget transport itself uses monotonicity and the rank slope of F.
open import Relation.Binary.Lattice.Bundles using (Lattice)
module HN.PerturbationTransport {c₁ ℓ₁ ℓ₁′ c₂ ℓ₂ ℓ₂′} (L₁ : Lattice c₁ ℓ₁ ℓ₁′) (L₂ : Lattice c₂ ℓ₂ ℓ₂′) where

open import Data.Nat.Base as ℕ using (ℕ)
open import Data.Integer.Base using (ℤ; +_; _+_; _-_; _*_; 0ℤ) renaming (_≤_ to _≤ᶻ_)
open import Data.Integer.Properties as ℤP using (≤-trans; ≤-reflexive)
open import Data.Integer.Tactic.RingSolver using (solve-∀)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality as PE using (_≡_)
import Lattice.Valued L₁ as LV₁
import Lattice.Valued L₂ as LV₂
import HN.PerturbationBound L₁ as PB₁
import HN.PerturbationBound L₂ as PB₂
open import HN.PerturbationBound L₂ using (mono-left)
private
  module M₁ = Lattice L₁
  module M₂ = Lattice L₂

module Transport
    (V₁ : LV₁.Valuation) (V₂ : LV₂.Valuation)
    (F : M₁.Carrier → M₂.Carrier) (mono : ∀ {x y} → x M₁.≤ y → F x M₂.≤ F y) (α : ℕ)
    (slope : ∀ {x y} → x M₁.≤ y →
       + LV₂.Valuation.val V₂ (F y) - + LV₂.Valuation.val V₂ (F x)
       ≤ᶻ (+ α) * (+ LV₁.Valuation.val V₁ y - + LV₁.Valuation.val V₁ x))
    (Δ : M₂.Carrier → ℤ) (B : ℤ) (0≤B : 0ℤ ≤ᶻ B) (lip : PB₂.Pairs.Lip V₂ Δ B) where

  private
    v₁ = LV₁.Valuation.val V₁
    v₂ = LV₂.Valuation.val V₂
    assoc* : ∀ b a r → b * (a * r) ≡ (b * a) * r
    assoc* = solve-∀

  pullback : PB₁.Pairs.Lip V₁ (λ x → Δ (F x)) (B * + α)
  pullback {x} {y} x≤y with lip (mono x≤y)
  ... | u , w = ≤-trans u (≤-trans (mono-left B _ _ 0≤B (slope x≤y)) (≤-reflexive (assoc* B (+ α) _)))
              , ≤-trans w (≤-trans (mono-left B _ _ 0≤B (slope x≤y)) (≤-reflexive (assoc* B (+ α) _)))

-- Counit slack of an adjunction F ⊣ G.
module Counit
    (V₂ : LV₂.Valuation) (F : M₁.Carrier → M₂.Carrier) (G : M₂.Carrier → M₁.Carrier)
    (counit : ∀ y → F (G y) M₂.≤ y) (ε : ℕ)
    (defect : ∀ y → + LV₂.Valuation.val V₂ y - + LV₂.Valuation.val V₂ (F (G y)) ≤ᶻ + ε)
    (Δ : M₂.Carrier → ℤ) (B : ℤ) (0≤B : 0ℤ ≤ᶻ B) (lip : PB₂.Pairs.Lip V₂ Δ B) where

  counit-slack : ∀ y → (Δ y - Δ (F (G y)) ≤ᶻ B * + ε) × (Δ (F (G y)) - Δ y ≤ᶻ B * + ε)
  counit-slack y with lip (counit y)
  ... | u , w = ≤-trans u (mono-left B _ _ 0≤B (defect y)) , ≤-trans w (mono-left B _ _ 0≤B (defect y))
