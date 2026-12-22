{-# OPTIONS --safe --without-K #-}
-- The five-site lower bound W(q) + W(q) ≤ price U for the paired target.
--
-- T. Eto, *The Integers We Thought We Knew*, v1, Theorem 7.8 ("The values of T_C"),
-- proof, paragraph "The target", p. 34,
-- https://hexagonmath.org/pdf/2612.04265v1#page=34 .
--
-- `Arithmetic.SquareDiagonalPrice.At.Prices.pairs-price` gives W(q · q) ≤ price U at
-- the alphabet Fin (q · q) of `U`.  The wire growth of
-- `Arithmetic.SquareValue.Value.growth`, in the form
--
--     split : 1 ≤ m → 1 ≤ n → W m ∙ W n ≤ W (m · n),
--
-- at m = n = q then gives `power-price`:  W q ∙ W q ≤ price U.
--
-- Route.  The queue also names a second route: view `U` as the second legwise power
-- of the q-letter pair tensor and apply the power lower law
-- `Arithmetic.SquarePreflatBound.Prices.lower` at q.  That route needs the
-- identification of `U` with `power _ 2` through the index change Fin (q^2) ≅ Fin (q · q)
-- and the lower power law at the five legs, in addition to `kept`.  The route
-- here needs `merge` (lower) at the five legs and `split`, which
-- `Arithmetic.SquareValue.Value.exact` already takes, and adds no hypothesis on powers.
--
-- Hypotheses, all at five legs and at the named tensors only: `kept`, `merge` and
-- `diagonal-law`, as in `Arithmetic.SquareDiagonalPrice`, and `split`.
-- Nonzero requirements: `kept` on the product (entry `1#`) and `merge` on the two
-- pairs (entries `1#`) are discharged there; no requirement remains.
open import Algebra.Bundles using (CommutativeSemiring; CommutativeMonoid)
module Arithmetic.SquarePowerPrice {c ℓ} (R : CommutativeSemiring c ℓ)
  (let open CommutativeSemiring R using (1#; 0#; _≈_; _≉_))
  (one≉zero : 1# ≉ 0#)
  {m e o} (M : CommutativeMonoid m e)
  (let open CommutativeMonoid M using () renaming (Carrier to V; _∙_ to _∙_))
  (_≤_ : V → V → Set o)
  (≤-trans : ∀ {x y z} → x ≤ y → y ≤ z → x ≤ z)
  where

open import Data.Nat.Base using (ℕ; suc; z≤n; s≤s) renaming (_*_ to _·_; _≤_ to _≤ⁿ_)
open import Data.List.Base using (length)
open import Data.Fin.Base using (Fin; zero)
open import Relation.Nullary using (¬_)
open import Tensor.Finite R using (Tensor)
open import Tensor.Restriction R using (Restricts)
open import Tensor.Zero R using (IsZero)
open import Tensor.Legwise using (module Ops)
open Ops R using (kron)
open import Arithmetic.SquarePairedTarget (CommutativeSemiring.semiring R) using (U)
open import Arithmetic.SquareDiagonalPairs R using (pairₐ; pairᵦ)
import Arithmetic.SquareStarOrder R as Order
open import Arithmetic.SquareRadialPrice R one≉zero using (shape5; zip5)
import Arithmetic.SquareDiagonalPrice R one≉zero as Diagonal

private
  inhabited : ∀ {q} → 1 ≤ⁿ q → Fin q
  inhabited (s≤s _) = zero

module Prices
  (price : ∀ {ds} → (Fin (length ds) → Order.Site) → Tensor ds → V)
  (kept : ∀ {d₀ d₁ d₂ d₃ d₄ e₀ e₁ e₂ e₃ e₄}
    {S : Tensor (shape5 d₀ d₁ d₂ d₃ d₄)} {T : Tensor (shape5 e₀ e₁ e₂ e₃ e₄)} →
    Restricts S T → ¬ IsZero T → ∀ y → price y T ≤ price y S)
  (merge : ∀ {d₀ d₁ d₂ d₃ d₄ e₀ e₁ e₂ e₃ e₄}
    (S : Tensor (shape5 d₀ d₁ d₂ d₃ d₄)) (T : Tensor (shape5 e₀ e₁ e₂ e₃ e₄)) is js →
    ¬ (S is ≈ 0#) → ¬ (T js ≈ 0#) → ∀ y → (price y S ∙ price y T) ≤ price y (kron zip5 S T))
  (W : ℕ → V)
  (split : ∀ m n → 1 ≤ⁿ m → 1 ≤ⁿ n → (W m ∙ W n) ≤ W (m · n))
  (diagonal-law : ∀ q → Fin q →
    W (q · q) ≤ (price (Order.At.sitesLast q) (pairₐ q) ∙ price (Order.At.sitesLast q) (pairᵦ q)))
  where

  -- The two q-letter wire charges are at most the price of `U` on the alphabet Fin (q · q).
  power-price : ∀ {q} → 1 ≤ⁿ q → (W q ∙ W q) ≤ price (Order.At.sitesLast q) (U {q})
  power-price {q} pos = ≤-trans (split q q pos pos)
    (Diagonal.At.Prices.pairs-price q M _≤_ ≤-trans price kept merge (W (q · q)) (diagonal-law q) (inhabited pos))
