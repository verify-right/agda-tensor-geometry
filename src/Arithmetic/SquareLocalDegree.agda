{-# OPTIONS --safe --without-K #-}
-- Degree bookkeeping for the local ε-exponent of Eto, Theorem 7.8 ("The values of T_C"), in
-- T. Eto, *The Integers We Thought We Knew*, v1, §7.3, pp. 33–34, https://hexagonmath.org/pdf/2612.04265v1#page=33 .
--
-- `Arithmetic.SquareFilterExponent.diagonal-exponent n h v₁ v₂ g` is
--   2hv₁ + (3n² ∸ (h² + 2hv₂)) + g²,
-- where n = q − 1, the truncated subtraction ∸ stands for Eto's exponent 3n² − h² − 2hv and h, v₁, v₂, g ≤ n index
-- the vertices and centre power of a single diagonal. This module isolates the arithmetic that bounds that
-- expression, independently of the filter identity that selects which (h, v₁, v₂, g) survive:
--
--   (1) h² + 2hv ≤ 3n²  for h, v ≤ n (`local-degree-bound`; the same inequality as
--       `Arithmetic.SquareFilterExponent.a′-exponent-natural`, proved here from scratch so this module has no
--       import-time dependency on that one).
--   (2) Clearing the truncated subtraction: (3n² ∸ (h² + 2hv)) + (h² + 2hv) ≡ 3n² (`local-degree-clear`), so the ∸
--       above never truncates below the true difference, for h, v ≤ n.
--   (3) Each local ε-exponent is at most 6n²: 2hv₁ + (3n² ∸ (h² + 2hv₂)) + g² ≤ 6n² for h, v₁, v₂, g ≤ n
--       (`local-epsilon-bound`), by bounding the three summands 2hv₁ ≤ 2n², the truncated term by 3n² and g² ≤ n².
--   (4) Summing the bound of (3) on both diagonals (a, a′) and (b, b′) of Theorem 7.8 gives the coarse total degree
--       bound 12n² (`local-epsilon-pair-bound`), valid for every n including n = 0, where both sides are 0.
--
-- These are coarse bounds: `Arithmetic.SquareFilterExponent.diagonal-exponent-square` later shows the surviving
-- terms sit exactly at 3n² + (g − h)², a sharper statement that needs the filter identity g + v₁ ≡ h + v₂. Here we
-- only bound the raw exponent before that identity is used, which is what is needed to know the exponent is a
-- natural number, i.e. that the defining subtraction does not truncate.
module Arithmetic.SquareLocalDegree where

open import Data.Nat.Base using (ℕ; _+_; _*_; _∸_; _≤_)
import Data.Nat.Properties as NP
open import Data.Nat.Tactic.RingSolver using (solve-∀)
open import Relation.Binary.PropositionalEquality using (_≡_)

------------------------------------------------------------------------
-- (1) The exponent subtracted in Eto's a′-leg is bounded by 3n².

local-degree-bound : ∀ n h v → h ≤ n → v ≤ n → h * h + 2 * h * v ≤ 3 * n * n
local-degree-bound n h v h≤n v≤n =
  NP.≤-trans (NP.+-mono-≤ (NP.*-mono-≤ h≤n h≤n) (NP.*-mono-≤ (NP.*-monoʳ-≤ 2 h≤n) v≤n)) (NP.≤-reflexive (three n))
  where
  three : ∀ n → n * n + 2 * n * n ≡ 3 * n * n
  three = solve-∀

------------------------------------------------------------------------
-- (2) The natural subtraction in the a′-exponent is exact, not truncated, for h, v ≤ n.

local-degree-clear : ∀ n h v → h ≤ n → v ≤ n → (3 * n * n ∸ (h * h + 2 * h * v)) + (h * h + 2 * h * v) ≡ 3 * n * n
local-degree-clear n h v h≤n v≤n = NP.m∸n+n≡m (local-degree-bound n h v h≤n v≤n)

------------------------------------------------------------------------
-- (3) Each local ε-exponent of a single diagonal is bounded by 6n².

local-epsilon-bound : ∀ n h v₁ v₂ g → h ≤ n → v₁ ≤ n → v₂ ≤ n → g ≤ n →
  2 * h * v₁ + (3 * n * n ∸ (h * h + 2 * h * v₂)) + g * g ≤ 6 * n * n
local-epsilon-bound n h v₁ v₂ g h≤n v₁≤n v₂≤n g≤n =
  NP.≤-trans (NP.+-mono-≤ (NP.+-mono-≤ 2hv₁≤2n² sub≤3n²) g²≤n²) (NP.≤-reflexive (six n))
  where
  2hv₁≤2n² : 2 * h * v₁ ≤ 2 * n * n
  2hv₁≤2n² = NP.*-mono-≤ (NP.*-monoʳ-≤ 2 h≤n) v₁≤n

  sub≤3n² : 3 * n * n ∸ (h * h + 2 * h * v₂) ≤ 3 * n * n
  sub≤3n² = NP.m∸n≤m (3 * n * n) (h * h + 2 * h * v₂)

  g²≤n² : g * g ≤ n * n
  g²≤n² = NP.*-mono-≤ g≤n g≤n

  six : ∀ n → 2 * n * n + 3 * n * n + n * n ≡ 6 * n * n
  six = solve-∀

------------------------------------------------------------------------
-- (4) Summing (3) on both diagonals gives the coarse total degree bound 12n², for every n including n = 0.

local-epsilon-pair-bound : ∀ n h v₁ v₂ g k u₁ u₂ g′ →
  h ≤ n → v₁ ≤ n → v₂ ≤ n → g ≤ n → k ≤ n → u₁ ≤ n → u₂ ≤ n → g′ ≤ n →
  (2 * h * v₁ + (3 * n * n ∸ (h * h + 2 * h * v₂)) + g * g)
    + (2 * k * u₁ + (3 * n * n ∸ (k * k + 2 * k * u₂)) + g′ * g′)
  ≤ 12 * n * n
local-epsilon-pair-bound n h v₁ v₂ g k u₁ u₂ g′ h≤n v₁≤n v₂≤n g≤n k≤n u₁≤n u₂≤n g′≤n =
  NP.≤-trans
    (NP.+-mono-≤ (local-epsilon-bound n h v₁ v₂ g h≤n v₁≤n v₂≤n g≤n) (local-epsilon-bound n k u₁ u₂ g′ k≤n u₁≤n u₂≤n g′≤n))
    (NP.≤-reflexive (twelve n))
  where
  twelve : ∀ n → 6 * n * n + 6 * n * n ≡ 12 * n * n
  twelve = solve-∀
