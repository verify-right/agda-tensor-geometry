{-# OPTIONS --safe --without-K #-}
-- The binary step for a normalized direct sum.
--
-- DirectSumFold.fold-restricts realises the entrywise sum as a restriction
-- of the direct sum of two equal shapes. Restriction monotonicity bounds
-- that price by the direct sum. Subadditivity of the direct sum, followed
-- by addition monotonicity, is NormalizedSum.Binary.Step.
-- DirectSumAdditivity.Prices.additive sends the step to the normalized
-- equivalence. Archimedean comparison and reflection of the price order
-- along positive powers remain hypotheses.
--
-- Eto, Theorem 3.5(a).
-- https://hexagonmath.org/pdf/2612.04265v1#page=10
open import Algebra.Bundles using (CommutativeSemiring)
module Arithmetic.AdditiveSumBound {c e p r o} (K : CommutativeSemiring c e)
  (V : CommutativeSemiring p r)
  (let open CommutativeSemiring V hiding (zero))
  (_≤_ : Carrier → Carrier → Set o)
  (ref : ∀ {x y} → x ≈ y → x ≤ y)
  (chain : ∀ {x y z} → x ≤ y → y ≤ z → x ≤ z)
  (anti : ∀ {x y} → x ≤ y → y ≤ x → x ≈ y)
  (mono : ∀ {x y u v} → x ≤ y → u ≤ v → (x + u) ≤ (y + v)) where

open import Data.List.Base using (_∷_; []; map; length)
open import Data.List.Properties using (length-map)
open import Data.Nat.Base using () renaming (_+_ to _+ⁿ_)
import Relation.Binary.PropositionalEquality as E
open import Tensor.Finite K using (Tensor)
open import Tensor.Legwise using (Zip; end; leg; module Ops)
open Ops K using (direct)
open import Arithmetic.DirectSumFold K using (fold-restricts)
open import Arithmetic.NormalizedPrice K V _≤_ using (Normalized)
open import Arithmetic.NormalizedSum K V _≤_ ref chain anti mono using (module Binary)
open import Arithmetic.DirectSumAdditivity K V _≤_ ref chain anti mono
  using (module Prices)

same : ∀ ds → Zip _+ⁿ_ ds ds (map (λ n → n +ⁿ n) ds)
same [] = end
same (n ∷ ds) = leg (same ds)

module Bound {arity} (P : Normalized arity) where
  open Normalized P
  open Binary P using (Step)

  -- Price of an equal direct sum, bounded by the sum of the prices.
  Sub : Set _
  Sub = ∀ {d ds fs} (z : Zip _+ⁿ_ (d ∷ ds) (d ∷ ds) fs)
        (A B : Tensor (d ∷ ds)) → length (d ∷ ds) E.≡ arity →
        price (direct z A B) ≤ (price A + price B)

  step : Sub → Step
  step sub {d = d} {ds = ds} h A B u pa pb =
    chain (restriction (E.trans (length-map (λ n → n +ⁿ n) shape) h)
            (fold-restricts z A B))
          (chain (sub z A B h) (mono pa pb))
    where
    shape = d ∷ ds
    z = same shape

module Sum {arity} (P : Normalized arity) (sub : Bound.Sub P) where
  open Prices P (Bound.step P sub) public
