{-# OPTIONS --safe --without-K #-}
-- The four-wire source power restricts to the paired target at the binomial
-- copy count.
--
-- SquareSupplyPower.At.composed states this at the padded count
-- suc (k · cutoff n) ^ 4. The copy step SquareSupplyPower.copy-restricts does
-- not mention the count, so the same source lift
-- restricts-power (supply-restricts C) k composes with the sharper witness
-- SquareBinomialPower.At.restricted, whose count is
-- choose (k · cutoff n + 4, 4). Both counts come from the same five-leg
-- leading relation SquareActionLead.At.leading; only the number of copies of
-- the powered supply tensor differs.
--
-- The legs are a, a′, b, b′, O, with the centre leg last, as in
-- SquareSupplyRestriction.At.source.
--
-- T. Eto, The Integers We Thought We Knew, v1, Theorem 7.8, pp. 33–34,
-- https://hexagonmath.org/pdf/2612.04265v1#page=33 .
open import Algebra.Bundles using (CommutativeRing)
module Arithmetic.SquareSourceBinomial {c ℓ} (R : CommutativeRing c ℓ) where

private module K = CommutativeRing R
open import Data.Fin.Base using (Fin; toℕ)
open import Data.List.Base using (List; length)
open import Data.Nat.Base using (ℕ; _*_; _+_; _<_)
open import Data.Product.Base using (_×_)
open import Relation.Binary.PropositionalEquality using (_≡_)
open import Polynomial.UnitNodeVanishing R using (Sep)
open import Probability.FixedWeight using (choose)
open import Tensor.Finite K.commutativeSemiring using (Tensor)
open import Tensor.Restriction K.commutativeSemiring using (Restricts; restricts-trans)
open import Tensor.Legwise using (module Ops)
open Ops K.commutativeSemiring using (power)
open import Arithmetic.CopyRestriction K.commutativeSemiring using (⟨_⟩⊗_)
open import Arithmetic.RestrictionPower K.commutativeSemiring using (restricts-power)
open import Arithmetic.SquareWeights R using (Weight)
open import Arithmetic.SquarePowerRestriction R using (cutoff)
open import Arithmetic.SquarePairedTarget K.semiring using (U)
open import Arithmetic.SquareSupplyPower R using (copy-restricts)
import Arithmetic.SquareActionCollapse R as Collapse
import Arithmetic.SquareBinomialPower R as Binomial
import Arithmetic.SquareSupplyRestriction K.commutativeSemiring as Source

module At (as : List K.Carrier) (sep : Sep as) (n : ℕ)
          (r : Fin (length as)) (er : toℕ r ≡ 2 * n)
          (enough : 4 * n < length as) (w : Weight (ℕ × ℕ)) where
  private
    module X = Collapse.At as sep n r er enough w
    module B = Binomial.At as sep n r er enough w
  open X using (q; C; S)
  open Source.At q (length as) using (source; supply-restricts)

  -- Copies of the powered source restrict to the same copies of the powered
  -- supply tensor. The count is arbitrary.
  lifted : ∀ m k → Restricts (⟨ m ⟩⊗ power (source C) k) (⟨ m ⟩⊗ power (S C) k)
  lifted m k = copy-restricts m (restricts-power (supply-restricts C) k)

  -- At the binomial count, composing with the five-leg witness.
  composed : ∀ k →
    Restricts (⟨ choose ((k * cutoff n) + 4) 4 ⟩⊗ power (source C) k)
              (power (U {q}) k)
  composed k = restricts-trans (lifted (choose ((k * cutoff n) + 4) 4) k)
                              (B.restricted k)
