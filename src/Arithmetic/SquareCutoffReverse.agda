{-# OPTIONS --safe --without-K #-}
-- Converse of `Arithmetic.SquareFilterExponent.cutoff-attained`.
--
-- `cutoff-attained` shows that, on both diagonals of Eto's degeneration (Theorem 7.8), the surviving
-- ε-exponent E = 6n² forces g ≡ h, g′ ≡ k, v₁ ≡ v₂, u₁ ≡ u₂. This module proves the converse: those four
-- equalities, together with the filter identities g + v₁ ≡ h + v₂ and g′ + u₁ ≡ k + u₂ that `Filter.At`
-- already needs to keep a term, force E ≡ 6n². Combined, the two directions give the iff
--   E ≡ 6n²  ⇔  (g ≡ h × g′ ≡ k) × (v₁ ≡ v₂ × u₁ ≡ u₂),
-- under the hypothesis that every label is ≤ n (`cutoff-attained⇔`). Both directions need h, v₂, k, u₂ ≤ n:
-- the forward direction through `cutoff-bound`'s use of `diagonal-exponent-square`, which needs
-- h² + 2hv₂ ≤ 3n² and similarly for k, u₂ (`a′-exponent-natural`); the backward direction for the same
-- reason, since it goes through the same identity `square-exponent-identity`.
--
-- n = 0 is the degenerate case: every label ≤ 0 is 0, the filter identities and the four equalities all
-- read 0 ≡ 0, and E ≡ 0 ≡ 6 · 0².
module Arithmetic.SquareCutoffReverse where

open import Data.Nat.Base using (ℕ; _+_; _*_; _≤_; ∣_-_∣)
import Data.Nat.Properties as NP
open import Data.Product.Base using (_×_; _,_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂)
open import Function.Bundles using (_⇔_; mk⇔)

open import Arithmetic.SquareFilterExponent
  using (square-exponent; square-exponent-identity; a′-exponent-natural; cutoff-attained)

------------------------------------------------------------------------
-- Backward direction: the four equalities (plus the filter identities) force E ≡ 6n².

cutoff-attained⇐ : ∀ {n h v₁ v₂ g k u₁ u₂ g′}
  → h ≤ n → v₂ ≤ n → k ≤ n → u₂ ≤ n
  → g + v₁ ≡ h + v₂ → g′ + u₁ ≡ k + u₂
  → (g ≡ h × g′ ≡ k) × (v₁ ≡ v₂ × u₁ ≡ u₂)
  → square-exponent n h v₁ v₂ g k u₁ u₂ g′ ≡ 6 * n * n
cutoff-attained⇐ {n} {h} {v₁} {v₂} {g} {k} {u₁} {u₂} {g′} h≤n v₂≤n k≤n u₂≤n eq eq′ ((g≡h , g′≡k) , _) =
  trans (square-exponent-identity n h v₁ v₂ g k u₁ u₂ g′ le le′ eq eq′)
        (trans (cong₂ (λ a b → 6 * n * n + a + b) (zero-square g≡h) (zero-square g′≡k))
               (collapse (6 * n * n)))
  where
  le : h * h + 2 * h * v₂ ≤ 3 * n * n
  le = a′-exponent-natural n h v₂ h≤n v₂≤n
  le′ : k * k + 2 * k * u₂ ≤ 3 * n * n
  le′ = a′-exponent-natural n k u₂ k≤n u₂≤n
  zero-square : ∀ {x y} → x ≡ y → ∣ x - y ∣ * ∣ x - y ∣ ≡ 0
  zero-square x≡y = cong₂ _*_ (NP.m≡n⇒∣m-n∣≡0 x≡y) (NP.m≡n⇒∣m-n∣≡0 x≡y)
  collapse : ∀ m → m + 0 + 0 ≡ m
  collapse m = trans (cong (_+ 0) (NP.+-identityʳ m)) (NP.+-identityʳ m)

------------------------------------------------------------------------
-- The iff.

cutoff-attained⇔ : ∀ {n h v₁ v₂ g k u₁ u₂ g′}
  → h ≤ n → v₂ ≤ n → k ≤ n → u₂ ≤ n
  → g + v₁ ≡ h + v₂ → g′ + u₁ ≡ k + u₂
  → (square-exponent n h v₁ v₂ g k u₁ u₂ g′ ≡ 6 * n * n)
    ⇔ ((g ≡ h × g′ ≡ k) × (v₁ ≡ v₂ × u₁ ≡ u₂))
cutoff-attained⇔ {n} {h} {v₁} {v₂} {g} {k} {u₁} {u₂} {g′} h≤n v₂≤n k≤n u₂≤n eq eq′ =
  mk⇔ (cutoff-attained {n} {h} {v₁} {v₂} {g} {k} {u₁} {u₂} {g′} le le′ eq eq′)
      (cutoff-attained⇐ {n} {h} {v₁} {v₂} {g} {k} {u₁} {u₂} {g′} h≤n v₂≤n k≤n u₂≤n eq eq′)
  where
  le : h * h + 2 * h * v₂ ≤ 3 * n * n
  le = a′-exponent-natural n h v₂ h≤n v₂≤n
  le′ : k * k + 2 * k * u₂ ≤ 3 * n * n
  le′ = a′-exponent-natural n k u₂ k≤n u₂≤n
