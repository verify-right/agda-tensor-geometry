{-# OPTIONS --safe --without-K #-}
-- `front` of the square chain is the push law of a preflat.
--
-- T. Eto, *The Integers We Thought We Knew*, v1, Definition 3.2 (law (push)) and
-- §7.2 (T1), https://hexagonmath.org/pdf/2612.04265v1#page=9 .
-- For a preflat F, a nonzero tensor T on legs V and a placement y' of V ∪ {O}, the tensor
-- `extend T` with a one-letter leg at O is h∗T for the inclusion h : V → V ∪ {O}, so
--   F (extend T ; y') = F (T ; y' ∘ h).
--
-- `Arithmetic.SquareUpperPlaced.Prices.front` asks only price T ≤ price (extend T), for the
-- unplaced price, at nonzero T.  Here it is derived from the splice law of
-- `Arithmetic.SquarePriceTransport.Placed.Adjoin`, read with the order reversed.  The
-- derivation shows what `front` needs from a placed price:
--
--   * one nonzero entry of T (the nonzero hypothesis of (push));
--   * the placement of the five legs restricts, along the legs of T, to the placement of
--     the four legs.  An unplaced price supplies this only by letting a leg's site depend
--     on its distance from the end of the list.
--
-- The converse inequality is the same law read the other way, so (push) gives equality.
-- Elementary bookkeeping; not a port of a formal source.
open import Algebra.Bundles using (CommutativeSemiring)
module Arithmetic.SquareFrontPush {c ℓ} (R : CommutativeSemiring c ℓ) where

open CommutativeSemiring R using (0#; _≈_)
open import Level using (Level)
open import Data.List.Base using (length)
open import Data.Nat.Base using () renaming (suc to sucⁿ)
open import Data.Fin.Base using (Fin; suc)
open import Function.Base using (_∘_)
open import Relation.Nullary using (¬_)
open import Tensor.Finite R using (Tensor; Index)
open import Arithmetic.StarRestriction R using (extend)
open import Arithmetic.SquarePriceTransport R using (splice; module Placed)

module Front {p v o} {P : Set p} {V : Set v} (_≤_ : V → V → Set o)
  (≤-refl : ∀ {x} → x ≤ x) (≤-trans : ∀ {x y z} → x ≤ y → y ≤ z → x ≤ z)
  (price : ∀ {ds} → (Fin (length ds) → P) → Tensor ds → V)
  where

  -- (push) adjoining a leg, in the direction that `at-front` states, is the order
  -- reversed: price (y ∘ skip) T ≤ price y (splice T).
  open Placed (λ x y → y ≤ x) ≤-refl (λ xy yz → ≤-trans yz xy) price using (Adjoin)

  Push : Set _
  Push = Adjoin

  -- A leg of dimension 1 in front is `extend`: the two tensors are the same function.
  front : Push → ∀ {ds} (T : Tensor ds) (i : Index ds) → ¬ (T i ≈ 0#) →
    (y : Fin (sucⁿ (length ds)) → P) → price (y ∘ suc) T ≤ price y (extend T)
  front push T i nz y = Adjoin.at-front push _ T i nz y
