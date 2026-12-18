{-# OPTIONS --safe --without-K #-}
-- Jordan–Hölder length invariance for cover chains in a valued lattice.
--
-- A `CoverChain a b n` is a chain a = m₀ ⋖ m₁ ⋖ … ⋖ mₙ ≈ b in which every step raises the valuation by one
-- (a cover). Then n = val b − val a (`length-val`), so any two cover chains between the same endpoints
-- have the same length (`jordan-hölder`): the length of a composition series is the valuation difference.
-- Each cover step is semistable (`HN.Covers.cover-semistable`), so a cover chain is a series with
-- semistable factors of rank one. Source: the length invariance of Chen–Jeannin's Jordan–Hölder filtrations
-- (`JordanHolder/Length.lean`) in the case where the payoff is the valuation difference; the general payoff
-- statement is not ported.
open import Relation.Binary.Lattice.Bundles using (Lattice)
module HN.JordanHolder {c ℓ₁ ℓ₂} (L : Lattice c ℓ₁ ℓ₂) where

open Lattice L renaming (Carrier to A)
open import Level using (_⊔_)
open import Data.Nat.Base using (ℕ; zero; suc; _+_)
open import Data.Nat.Properties using (+-suc; +-cancelˡ-≡)
open import Relation.Binary.PropositionalEquality as PE using (_≡_)
open import Lattice.Valued L using (Valuation; module Valuation; val-cong)

module Core (V : Valuation) where
  open Valuation V

  data CoverChain : A → A → ℕ → Set (c ⊔ ℓ₁ ⊔ ℓ₂) where
    stop : ∀ {a b} → a ≈ b → CoverChain a b 0
    step : ∀ {a m b n} → a ≤ m → val m ≡ suc (val a) → CoverChain m b n → CoverChain a b (suc n)

  length-val : ∀ {a b n} → CoverChain a b n → val b ≡ val a + n
  length-val (stop e) = PE.trans (PE.sym (val-cong V e)) (PE.sym (Data.Nat.Properties.+-identityʳ _))
  length-val {a} (step {m = m} {n = n} _ e ch) = PE.trans (length-val ch) (PE.trans (PE.cong (λ t → t + n) e) (PE.sym (+-suc (val a) n)))

  jordan-hölder : ∀ {a b m n} → CoverChain a b m → CoverChain a b n → m ≡ n
  jordan-hölder c₁ c₂ = +-cancelˡ-≡ _ _ _ (PE.trans (PE.sym (length-val c₁)) (length-val c₂))
