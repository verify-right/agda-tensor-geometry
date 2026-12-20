{-# OPTIONS --safe --without-K #-}
-- Pairing the two diagonal filters of Eto, Theorem 7.8 ("The values of T_C"), in
-- T. Eto, *The Integers We Thought We Knew*, v1, §7.3, pp. 33–34, https://hexagonmath.org/pdf/2612.04265v1#page=33 .
--
-- Theorem 7.8 runs the degeneration of `Arithmetic.SquareFilterExponent` on two diagonals at once: (a, a′) carries
-- labels (h, v₁, v₂, g) and (b, b′) carries labels (k, u₁, u₂, g′), both filtered at the same centre 2n of the same
-- node list.  The output coefficient at a joint entry is the product of the two `Filter.At.filtered-sum` values.  By
-- `Filter.At.survives`/`vanishes` each factor is 1# when its own label equation holds and 0# otherwise, so the
-- product is
--   1#  exactly when both equations g + v₁ ≡ h + v₂ and g′ + u₁ ≡ k + u₂ hold (`paired-survives`),
--   0#  if either fails (`paired-vanishes-left`, `paired-vanishes-right`, covering all three remaining cases).
-- This is pure ring bookkeeping (`zeroˡ`, `zeroʳ`, `*-identityˡ`); no new arithmetic identity is proved here.
module Arithmetic.SquareFilterPair where

open import Data.Nat.Base using (ℕ; _+_; _*_; _≤_; _<_)
open import Data.List.Base using (List; length)
open import Data.Fin.Base using (Fin; toℕ)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
open import Algebra.Bundles using (CommutativeRing)

open import Arithmetic.SquareFilterExponent using (module Filter)

module Pair {c ℓ} (R : CommutativeRing c ℓ) where

  open CommutativeRing R using (Carrier; _≈_; 1#; 0#; zeroˡ; zeroʳ; *-identityˡ; *-cong; refl)
    renaming (_*_ to _·_; trans to ≈-trans)
  open import Polynomial.UnitNodeVanishing R using (Sep)

  module Both (as : List Carrier) (sep : Sep as) (n : ℕ)
            (centre : Fin (length as)) (centre≡ : toℕ centre ≡ 2 * n) (nodes : 4 * n < length as)
    where
    open Filter R using (module At)
    open At as sep n centre centre≡ nodes using (filtered-sum; survives; vanishes)

    -- The joint coefficient on both diagonals: the product of the two filtered sums.
    paired : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Carrier
    paired h v₁ v₂ g k u₁ u₂ g′ = filtered-sum h v₁ v₂ g · filtered-sum k u₁ u₂ g′

    -- Both label equations hold: the product is 1#.
    paired-survives : ∀ {h v₁ v₂ g k u₁ u₂ g′} →
      h ≤ n → v₁ ≤ n → v₂ ≤ n → g ≤ n → g + v₁ ≡ h + v₂ →
      k ≤ n → u₁ ≤ n → u₂ ≤ n → g′ ≤ n → g′ + u₁ ≡ k + u₂ →
      paired h v₁ v₂ g k u₁ u₂ g′ ≈ 1#
    paired-survives h≤n v₁≤n v₂≤n g≤n eq k≤n u₁≤n u₂≤n g′≤n eq′ =
      ≈-trans (*-cong (survives h≤n v₁≤n v₂≤n g≤n eq) (survives k≤n u₁≤n u₂≤n g′≤n eq′)) (*-identityˡ 1#)

    -- The first label equation fails: the product is 0#, regardless of the second factor.
    paired-vanishes-left : ∀ {h v₁ v₂ g k u₁ u₂ g′} →
      h ≤ n → v₁ ≤ n → v₂ ≤ n → g ≤ n → g + v₁ ≢ h + v₂ →
      k ≤ n → u₁ ≤ n → u₂ ≤ n → g′ ≤ n →
      paired h v₁ v₂ g k u₁ u₂ g′ ≈ 0#
    paired-vanishes-left {h} {v₁} {v₂} {g} {k} {u₁} {u₂} {g′} h≤n v₁≤n v₂≤n g≤n ne k≤n u₁≤n u₂≤n g′≤n =
      ≈-trans (*-cong (vanishes h≤n v₁≤n v₂≤n g≤n ne) (refl {x = filtered-sum k u₁ u₂ g′})) (zeroˡ (filtered-sum k u₁ u₂ g′))

    -- The second label equation fails: the product is 0#, regardless of the first factor.
    paired-vanishes-right : ∀ {h v₁ v₂ g k u₁ u₂ g′} →
      h ≤ n → v₁ ≤ n → v₂ ≤ n → g ≤ n →
      k ≤ n → u₁ ≤ n → u₂ ≤ n → g′ ≤ n → g′ + u₁ ≢ k + u₂ →
      paired h v₁ v₂ g k u₁ u₂ g′ ≈ 0#
    paired-vanishes-right {h} {v₁} {v₂} {g} {k} {u₁} {u₂} {g′} h≤n v₁≤n v₂≤n g≤n k≤n u₁≤n u₂≤n g′≤n ne′ =
      ≈-trans (*-cong (refl {x = filtered-sum h v₁ v₂ g}) (vanishes k≤n u₁≤n u₂≤n g′≤n ne′)) (zeroʳ (filtered-sum h v₁ v₂ g))
