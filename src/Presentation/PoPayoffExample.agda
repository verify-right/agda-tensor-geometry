{-# OPTIONS --safe --without-K #-}
-- Jordan–Hölder for the common slope of two stability conditions.
--
-- Two integer payoffs E₁, E₂ on the same lattice, each supermodular and ≤ 0, give a payoff
-- E = (E₁, E₂) in ℤ × ℤ with the componentwise order. That order is partial, not total: (1,0) and (0,1)
-- are incomparable (`incomparable`), so no lexicographic or single-integer payoff reproduces it. The
-- theorem of `HN.JordanHolderPayoff` still applies (`jordan-hölder`): any two Jordan–Hölder filtrations
-- whose steps have both slopes, and admit no intermediate point with both slopes, have the same length.
-- Its steps are chains in Z₁ ∩ Z₂, `pair-zero`.
open import Relation.Binary.Lattice.Bundles using (Lattice)
module Presentation.PoPayoffExample {c ℓ₁ ℓ₂} (L : Lattice c ℓ₁ ℓ₂) where

open Lattice L renaming (Carrier to A)
open import Level using (_⊔_)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Data.Integer.Base using (ℤ; +_; _+_; 0ℤ) renaming (_≤_ to _≤ᶻ_)
import Data.Integer.Base
open import Data.Nat.Base using (z≤n)
import Data.Integer.Properties as ZP
open import Relation.Nullary using (Dec; ¬_)
open import Relation.Binary.PropositionalEquality as PE using (_≡_)
open import Algebra.PoMonoid using (PoMonoid)
open import Algebra.PoMonoidInstances
open import Lattice.Valued L using (Valuation; Strict)
import HN.JordanHolderPayoff L as JHP

G : PoMonoid _ _
G = ℤ-po ×-po ℤ-po

-- The order is genuinely partial.
incomparable : ¬ (PoMonoid._≤_ G ((+ 1) , 0ℤ) (0ℤ , (+ 1))) × ¬ (PoMonoid._≤_ G (0ℤ , (+ 1)) ((+ 1) , 0ℤ))
incomparable = (λ { (Data.Integer.Base.+≤+ () , _) }) , (λ { (_ , Data.Integer.Base.+≤+ ()) })

module Pair (E₁ E₂ : A → ℤ)
            (s₁ : ∀ x y → E₁ x + E₁ y ≤ᶻ E₁ (x ∨ y) + E₁ (x ∧ y)) (s₂ : ∀ x y → E₂ x + E₂ y ≤ᶻ E₂ (x ∨ y) + E₂ (x ∧ y))
            (n₁ : ∀ x → E₁ x ≤ᶻ 0ℤ) (n₂ : ∀ x → E₂ x ≤ᶻ 0ℤ)
            (V : Valuation) (strict : Strict V) (dec : ∀ a b → Dec (a ≤ b)) where

  E : A → ℤ × ℤ
  E x = E₁ x , E₂ x

  open JHP.Core G E (λ x y → s₁ x y , s₂ x y) (λ x → n₁ x , n₂ x) V strict dec public

  -- Payoff zero for the pair means payoff zero for both.
  pair-zero : ∀ x → (E₁ x ≡ 0ℤ) × (E₂ x ≡ 0ℤ) → E x ≡ (0ℤ , 0ℤ)
  pair-zero x (p , q) = PE.cong₂ _,_ p q
