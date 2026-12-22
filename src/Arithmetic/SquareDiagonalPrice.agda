{-# OPTIONS --safe --without-K #-}
-- Pricing the paired target by its two opposite pairs.
--
-- T. Eto, *The Integers We Thought We Knew*, v1, Theorem 7.8 ("The values of T_C"),
-- proof, paragraph "The target", pp. 33–34,
-- https://hexagonmath.org/pdf/2612.04265v1#page=33 .
--
-- `SquarePairedTarget.U` on the alphabet Fin (q · q) is the legwise product of the
-- two identity tensors `pairₐ` on (a, a′) and `pairᵦ` on (b, b′), each on shape with
-- three legs of dimension 1 (`Arithmetic.SquareDiagonalPairs`).  The pairs sit at
-- the opposite vertices a, a′ and b, b′ of the square, at distance 2.
--
-- This module proves, for the placement (a, a′, b, b′, O):
--
--   * `kron-restricts-U`: `U` restricts to the product, by the coordinate maps
--     `quotient 1` and `remainder (q · q)` of `Arithmetic.SquareDiagonalPairs.transport`
--     (`transport-maps`), so the product costs at most `U`;
--   * `product-nonzero`: the product has a nonzero entry, by
--     `Arithmetic.SquarePairProduct.entry`;
--   * `pairs-price`: `W (q · q) ≤ price U`, from the two hypotheses `kept` and `merge`
--     below and the local wire law `diagonal-law` at the two pairs.
--
-- Hypotheses.  All are at five legs and at the named tensors only.
--
--   `kept`          restriction does not increase the price of a nonzero target;
--   `merge`         the price of a legwise product of two tensors with a nonzero
--                   entry each is at least the sum of their prices at the same
--                   placement: the `≥` reading of
--                   `Arithmetic.SquarePriceTransport.Placed.Merge` at `zip5`;
--   `diagonal-law`  for every positive q, W (q · q) ≤ price pairₐ ∙ price pairᵦ.
--                   This is the unproved wire law of the theorem, used only at
--                   these two pairs.  It is the lower bound for the pair prices,
--                   not a statement about `U`.
--
-- Elementary bookkeeping; not a port of a formal source.
open import Algebra.Bundles using (CommutativeSemiring)
module Arithmetic.SquareDiagonalPrice {c ℓ} (R : CommutativeSemiring c ℓ)
  (let open CommutativeSemiring R using (1#; 0#; _≈_; _≉_))
  (one≉zero : 1# ≉ 0#) where

open CommutativeSemiring R using (Carrier; sym; trans; semiring)
open import Algebra.Bundles using (CommutativeMonoid)
open import Data.Nat.Base using (ℕ; suc) renaming (_*_ to _·_; _≤_ to _≤ⁿ_)
open import Data.List.Base using (_∷_; []; length)
open import Data.Fin.Base using (Fin; zero; combine; quotient; remainder)
open import Data.Product.Base using (_,_)
open import Data.Unit.Base using (tt)
open import Relation.Nullary using (¬_)
import Relation.Binary.PropositionalEquality as E
open import Tensor.Finite R using (Tensor)
open import Tensor.Index using (Index)
open import Tensor.Restriction R using (Restricts)
open import Tensor.Zero R using (IsZero)
open import Tensor.Legwise using (module Ops)
open Ops R using (kron)
open import Arithmetic.SquareStar semiring using (I-diag)
open import Arithmetic.SquarePairedTarget semiring using (output; U)
open import Arithmetic.SquareProductRestriction R using (IndexMap; _∷_; []; apply; restricts-by; pairIx; kron-pairIx)
open import Arithmetic.SquareDiagonalPairs R
  using (pairₐ; pairᵦ; zip-pairs; productShape; transport; transport-agrees)
open import Arithmetic.SquarePairProduct R one≉zero using (entry; matched-index; product-matched)
import Arithmetic.SquareStarOrder R as Order
open import Arithmetic.SquareRadialPrice R one≉zero using (shape5; zip5; z₁)

one-nonzero : ∀ {x} → x ≈ 1# → ¬ (x ≈ 0#)
one-nonzero e z = one≉zero (trans (sym e) z)

module At (q : ℕ) where

  product : Tensor (productShape q)
  product = kron (zip-pairs q) (pairₐ q) (pairᵦ q)

  -- `transport` as one coordinate map per leg.
  transport-maps : IndexMap (productShape q) (output q)
  transport-maps =
    quotient {q · q} 1 ∷ quotient {q · q} 1 ∷ remainder {1} (q · q) ∷ remainder {1} (q · q) ∷ (λ x → x) ∷ []

  -- `U` restricts to the product: the product is `U` read through `transport`.
  kron-restricts-U : Restricts (U {q}) product
  kron-restricts-U = restricts-by transport-maps (λ i → sym (transport-agrees q i))

  -- The product has a nonzero entry.
  product-nonzero : Fin q → ¬ IsZero product
  product-nonzero m z = entry q m m m m (z (product-matched q m m m m))

  -- Each pair has a nonzero entry at a matched label.
  pairₐ-nonzero : (m : Fin q) → ¬ (pairₐ q (combine m m , combine m m , z₁ , z₁ , z₁ , tt) ≈ 0#)
  pairₐ-nonzero m = one-nonzero (I-diag (combine m m))

  pairᵦ-nonzero : (m : Fin q) → ¬ (pairᵦ q (z₁ , z₁ , combine m m , combine m m , z₁ , tt) ≈ 0#)
  pairᵦ-nonzero m = one-nonzero (I-diag (combine m m))

  open Order.At q using (sitesLast)

  module Prices {m e o} (M : CommutativeMonoid m e)
    (let open CommutativeMonoid M using () renaming (Carrier to V; _∙_ to _∙_))
    (_≤_ : V → V → Set o)
    (≤-trans : ∀ {x y z} → x ≤ y → y ≤ z → x ≤ z)
    (price : ∀ {ds} → (Fin (length ds) → Order.Site) → Tensor ds → V)
    -- Restriction does not increase the price of a nonzero target, at five legs.
    (kept : ∀ {d₀ d₁ d₂ d₃ d₄ e₀ e₁ e₂ e₃ e₄}
      {S : Tensor (shape5 d₀ d₁ d₂ d₃ d₄)} {T : Tensor (shape5 e₀ e₁ e₂ e₃ e₄)} →
      Restricts S T → ¬ IsZero T → ∀ y → price y T ≤ price y S)
    -- The price of a product of two tensors, each with a nonzero entry, is at least the sum of their prices.
    (merge : ∀ {d₀ d₁ d₂ d₃ d₄ e₀ e₁ e₂ e₃ e₄}
      (S : Tensor (shape5 d₀ d₁ d₂ d₃ d₄)) (T : Tensor (shape5 e₀ e₁ e₂ e₃ e₄)) is js →
      ¬ (S is ≈ 0#) → ¬ (T js ≈ 0#) → ∀ y → (price y S ∙ price y T) ≤ price y (kron zip5 S T))
    -- The charge W at the alphabet of the pairs, and the local wire law at the two pairs.
    (W : V)
    (diagonal-law : Fin q → W ≤ (price sitesLast (pairₐ q) ∙ price sitesLast (pairᵦ q)))
    where

    -- The two opposite pairs cost at least W, hence so does `U`.
    pairs-price : Fin q → W ≤ price sitesLast (U {q})
    pairs-price m = ≤-trans (diagonal-law m) (≤-trans
      (merge (pairₐ q) (pairᵦ q) (combine m m , combine m m , z₁ , z₁ , z₁ , tt)
             (z₁ , z₁ , combine m m , combine m m , z₁ , tt) (pairₐ-nonzero m) (pairᵦ-nonzero m) sitesLast)
      (kept kron-restricts-U (product-nonzero m) sitesLast))
