{-# OPTIONS --safe --without-K #-}
-- Price of a rank-factorized matrix under the normalized price laws.
--
-- Arithmetic.TwoSiteNormalForm gives both restrictions between X = U · V and
-- the rank-sized identity. NormalizedPrice.restriction is monotone in each
-- direction, so antisymmetry identifies the two prices. The identity, read as
-- a two-leg tensor, is the shared-wire tensor CopyRestriction.unit of width r:
-- its entry is the identity matrix. Laws.shared therefore prices it by r copies
-- of the unit. No distance is used.
--
-- The zero approximant is priced by Laws.price-zero, which does not use the
-- rank. A positive width is required only when a scaled comparison
-- n × price X ≈ n × (r × 1#) is cancelled back to the unscaled price.
--
-- Eto, Proposition 5.5: at two sites the normalized value is the rank, and the
-- distance is the width. https://hexagonmath.org/pdf/2612.04265v1#page=22
-- The division of a geometric functional by that distance is not performed here.
open import Algebra.Bundles using (CommutativeSemiring)
module Arithmetic.TwoSitePrice
  {c e p r ℓo} (K : CommutativeSemiring c e)
  (V : CommutativeSemiring p r)
  (_≤_ : CommutativeSemiring.Carrier V → CommutativeSemiring.Carrier V → Set ℓo) where

open import Data.Nat.Base using (ℕ; NonZero)
open import Data.Fin.Base using (Fin)
open import Data.List.Base using ([] ; _∷_)
open import Data.Product.Base using (_,_)
open import Data.Unit.Base using (tt)
open import Relation.Binary.PropositionalEquality using (refl)
open import Tensor.Finite K using (Tensor; _≈ᵗ_)
open import Tensor.Zero K using (IsZero)
open import Matrix.Base (CommutativeSemiring.semiring K)
  using (Matrix; _·_; _≋_; I)
open import Arithmetic.NormalizedPrice K V _≤_ using (Normalized; module Laws)
open import Arithmetic.CopyRestriction K using (unit; unit-entry)
import Arithmetic.TwoSiteNormalForm K as NF
open CommutativeSemiring K using (_≈_; sym; trans; *-identityʳ)
open import Algebra.Properties.Semiring.Mult (CommutativeSemiring.semiring V)
  using (_×_; ×-congʳ)

module VV = CommutativeSemiring V
1ᵥ = VV.1#
0ᵥ = VV.0#

-- The shared-wire tensor on two legs of alphabet r is the identity matrix.
identity-match : ∀ {r d e} (i : Fin r) (j : Fin r) →
  unit r (d ∷ e ∷ []) (i , j , tt) ≈ NF.idTensor {r} (i , j , tt)
identity-match {r} {d} {e} i j =
  trans (unit-entry {r} {d} {e ∷ []} i (j , tt)) (*-identityʳ (I i j))

module Valuation (P : Normalized 2)
  (anti : ∀ {a b} → a ≤ b → b ≤ a → VV._≈_ a b) where
  open Normalized P
  open Laws P anti

  private
    same : ∀ {r} → NF.idTensor {r} ≈ᵗ unit r (r ∷ r ∷ [])
    same {r} (i , j , tt) = sym (identity-match {r} {r} {r} i j)

  identity-price : ∀ {r} → VV._≈_ (price (NF.idTensor {r})) (r × 1ᵥ)
  identity-price {r} =
    VV.trans (congruent refl same) (shared r (r ∷ r ∷ []) refl)

  module Factors {m n r : ℕ}
    (U : Matrix m r) (Vt : Matrix r n)
    (L : Matrix r m) (Rgt : Matrix n r)
    (leftInv : L · U ≋ I) (rightInv : Vt · Rgt ≋ I) where
    open NF.Factors U Vt L Rgt leftInv rightInv

    -- Both restrictions. The zero tensor is not this case.
    grouped : VV._≈_ (price (NF.asTensor X)) (r × 1ᵥ)
    grouped = VV.trans
      (anti (restriction refl from-identity) (restriction refl to-identity))
      identity-price

    -- Scaling holds for every width, including zero.
    scaled : ∀ k → VV._≈_ (k × price (NF.asTensor X)) (k × (r × 1ᵥ))
    scaled k = ×-congʳ k grouped

    -- Cancelling the width uses a positive number of copies.
    module ByWidth
      (cancel : ∀ {k a b} → NonZero k → VV._≈_ (k × a) (k × b) → VV._≈_ a b) where

      unscale : ∀ k → {{nz : NonZero k}} →
        VV._≈_ (k × price (NF.asTensor X)) (k × (r × 1ᵥ)) →
        VV._≈_ (price (NF.asTensor X)) (r × 1ᵥ)
      unscale k {{nz}} eq = cancel nz eq

  -- A zero tensor of arity 2 is priced by the zero law, not by a rank.
  zero-approximant : ∀ {d e} (T : Tensor (d ∷ e ∷ [])) → IsZero T →
    VV._≈_ (price T) 0ᵥ
  zero-approximant T z = price-zero T refl z
