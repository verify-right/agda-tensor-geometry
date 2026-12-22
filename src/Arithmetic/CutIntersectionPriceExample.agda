{-# OPTIONS --safe --without-K #-}
-- A three-site seam: two endpoints a, b and one interior site z.
--
-- The five-point triangle of Arithmetic.PathHullExample is not reused:
-- its hypotheses are `Between` certificates for the auxiliary points u
-- and z only, while a seam label price needs a certificate for every
-- site of the seam mask, including the endpoints. Here the whole
-- certificate family is an argument, as in Arithmetic.CutIntersectionPrice.
--
-- The price δ is arbitrary subject to the geometry laws of
-- Arithmetic.PathHull.Geometry over (ℕ, +, ≤). No numeric value of δ is
-- claimed; the statement proved is that the seam price equals the
-- endpoint distance d a b.
module Arithmetic.CutIntersectionPriceExample where

open import Arithmetic.CutIntersectionPrice {3} using (module Price)
open import Arithmetic.Intersecting {3} using (module Prices)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Fin.Subset
open import Data.Nat.Base using (ℕ; _≤_; _+_)
import Data.Nat.Properties as N
open import Data.Vec.Base using ([]; _∷_; here; there)
open import Relation.Binary.PropositionalEquality using (_≡_)

private
  a b z : Fin 3
  a = zero
  b = suc zero
  z = suc (suc zero)

  -- The seam: both endpoints and the interior site.
  K : Subset 3
  K = inside ∷ inside ∷ inside ∷ []

  module P = Prices N.+-0-commutativeMonoid _≤_ N.≤-reflexive N.≤-trans N.+-mono-≤

module Segment (δ : Subset 3 → ℕ) (sub : P.Intersecting δ)
  (point : ∀ i → δ ⁅ i ⁆ ≡ 0)
  (grows : ∀ {I J} → Nonempty I → I ⊆ J → δ I ≤ δ J) where

  private
    module Q = Price N.+-0-commutativeMonoid _≤_ N.≤-reflexive N.≤-trans
      N.+-mono-≤ δ sub point grows (λ B _ → N.+-cancelʳ-≤ (δ B)) N.≤-antisym

  open Q using (d; Between)

  -- Every site of K lies on the segment from a to b. The three
  -- certificates are supplied by the caller.
  module _ (line : ∀ {x} → x ∈ K → Between a x b) where

    private
      module S = Q.Seam K a b here (there here) line

    -- The seam label price, the first component of `collinear`.
    seam-price : δ K ≡ d a b
    seam-price = S.label-price

    -- The interior site is no further from an endpoint than the
    -- endpoints are from each other.
    interior-bound : d a z ≤ d a b
    interior-bound = S.seam-diameter here (there (there here))
