{-# OPTIONS --safe --without-K #-}
-- The upper bound  price T ≤ W q  for a nonzero tensor on four q-legs.
--
-- T. Eto, *The Integers We Thought We Knew*, v1, Theorem 7.8 ("The values of T_C"),
-- proof, paragraph "The upper bound", p. 34,
-- https://hexagonmath.org/pdf/2612.04265v1#page=34 .
--
-- Chain:  price T ≤ price (extend T) ≤ price (star ds) ≤ W q.
--
--   front    price T ≤ price (extend T) for T nonzero.  This is `Value.Bounds.erase`
--            restricted to nonzero T.  It is NOT derivable from `kept`: a restriction
--            has the same number of legs as its source, and `extend T` has one more
--            leg than T.  `Placed.Adjoin.at-front` gives the opposite inequality
--            price (extend T) ≤ price T.  `front` is therefore a field.
--   kept     `StarRestriction.prepare T : Restricts (star ds) (extend T)`, with
--            `extend T` nonzero when T is.
--   budget   `SquareRadialPrice.At.Prices.radial-budget` at L = q, against W q.
--
-- The price is unplaced.  The placed price of `SquareRadialPrice` is the one that ignores
-- its placement, `placed y T = price T`; `kept` and `merge-upper` are then the unplaced
-- laws read at every placement.  `merge-upper` is needed at five legs only.
-- Nonzero requirements: `upper` takes ¬ IsZero T; those of `radial-budget` are discharged
-- there.  The remaining field is `wire-bound`: the four unit wires of the radial star,
-- priced at (O, a, a′, b, b′), have product of prices at most W q.
open import Algebra.Bundles using (CommutativeSemiring; CommutativeMonoid)
module Arithmetic.SquareUpperPlaced {c ℓ} (R : CommutativeSemiring c ℓ)
  (let open CommutativeSemiring R using (1#; 0#; _≈_; _≉_))
  (one≉zero : 1# ≉ 0#)
  {m e o} (M : CommutativeMonoid m e)
  (let open CommutativeMonoid M using () renaming (Carrier to V; _∙_ to _∙_))
  (_≤_ : V → V → Set o)
  (≤-refl : ∀ {x} → x ≤ x)
  (≤-trans : ∀ {x y z} → x ≤ y → y ≤ z → x ≤ z)
  (∙-mono : ∀ {x y u v} → x ≤ y → u ≤ v → (x ∙ u) ≤ (y ∙ v))
  where

open import Data.Nat.Base using (ℕ; s≤s) renaming (_≤_ to _≤ⁿ_)
open import Data.List.Base using (_∷_; []; length)
open import Data.Fin.Base using (Fin; zero)
open import Data.Product.Base using (_,_)
open import Relation.Nullary using (¬_)
open import Tensor.Finite R using (Tensor)
open import Tensor.Restriction R using (Restricts)
open import Tensor.Zero R using (IsZero)
open import Tensor.Legwise using (module Ops)
open Ops R using (kron)
open import Arithmetic.StarRestriction R using (star; extend; prepare)
open import Arithmetic.SquareRadialPrice R one≉zero using (shape5; zip5)
import Arithmetic.SquareRadialPrice R one≉zero as RadialPrice
import Arithmetic.SquareRadialStar R as Radial
import Arithmetic.SquareStarOrder R as Order

private
  inhabited : ∀ {q} → 1 ≤ⁿ q → Fin q
  inhabited (s≤s _) = zero

module Prices
  (price : ∀ {ds} → Tensor ds → V)
  (kept : ∀ {ds es} {S : Tensor ds} {T : Tensor es} →
    Restricts S T → ¬ IsZero T → price T ≤ price S)
  (front : ∀ {ds} (T : Tensor ds) → ¬ IsZero T → price T ≤ price (extend T))
  (merge-upper : ∀ {d₀ d₁ d₂ d₃ d₄ e₀ e₁ e₂ e₃ e₄}
    (S : Tensor (shape5 d₀ d₁ d₂ d₃ d₄)) (T : Tensor (shape5 e₀ e₁ e₂ e₃ e₄)) is js →
    ¬ (S is ≈ 0#) → ¬ (T js ≈ 0#) → price (kron zip5 S T) ≤ (price S ∙ price T))
  (W : ℕ → V)
  where

  private
    placed : ∀ {ds} → (Fin (length ds) → Order.Site) → Tensor ds → V
    placed _ T = price T

  module At (q : ℕ) where
    open Radial.At q using (legs)
    open RadialPrice.At q using (wire₁; wire₂; wire₃; wire₄)

    wire-charge : V
    wire-charge = price wire₁ ∙ (price wire₂ ∙ (price wire₃ ∙ price wire₄))

    private
      module RP = RadialPrice.At.Prices q M _≤_ ≤-refl ≤-trans ∙-mono placed
        (λ r nzT y → kept r nzT) (λ S T is js nzS nzT y → merge-upper S T is js nzS nzT)

    -- price (star legs) ≤ W q, given the wire bound.
    budget : 1 ≤ⁿ q → wire-charge ≤ W q → price (star legs) ≤ W q
    budget pos bound = RP.radial-budget (inhabited pos) bound

    -- price T ≤ W q for T nonzero on four q-legs.
    upper : 1 ≤ⁿ q → wire-charge ≤ W q → (T : Tensor legs) → ¬ IsZero T → price T ≤ W q
    upper pos bound T nz = ≤-trans (front T nz)
      (≤-trans (kept (prepare T) (λ z → nz (λ i → z (zero , i)))) (budget pos bound))
