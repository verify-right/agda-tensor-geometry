{-# OPTIONS --safe --without-K #-}
-- Batch 4, B4. The five-leg action SquareActionLead.At.leading satisfies the
-- hypothesis of BinomialPower.BinomialPowers.restrict-binomial, which replaces
-- the padded copy count suc (k · cutoff n) ^ 4 of SquarePowerRestriction.Five
-- by the exact binomial count choose (k · cutoff n + 4, 4).
-- Eto, Theorem 7.8, the sharper copy count before the price bound.
-- https://hexagonmath.org/pdf/2612.04265v1#page=33
open import Algebra.Bundles using (CommutativeRing)
module Arithmetic.SquareBinomialPower {c ℓ} (R : CommutativeRing c ℓ) where

private module K = CommutativeRing R
open import Data.Nat.Base using (ℕ; _*_; _+_; _<_)
open import Data.List.Base using (List; length)
open import Data.Fin.Base using (Fin; toℕ)
open import Data.Product.Base using (_×_)
open import Relation.Binary.PropositionalEquality using (_≡_)
open import Polynomial.UnitNodeVanishing R using (Sep)
open import Polynomial.ListRing R using (polyRing)
open import Arithmetic.SquareWeights R using (Weight)
open import Arithmetic.SquarePairedTarget K.semiring using (U)
open import Arithmetic.ListMapDegeneration R using (laws; one; mul)
open import Arithmetic.SquarePowerRestriction R using (cutoff)
open import Probability.FixedWeight using (choose)
open import Tensor.Restriction K.commutativeSemiring using (Restricts)
open import Tensor.Legwise using (module Ops)
open import Arithmetic.CopyRestriction K.commutativeSemiring using (⟨_⟩⊗_)
import Arithmetic.BinomialPower K.commutativeSemiring
  (CommutativeRing.commutativeSemiring polyRing) laws as BP
open BP.BinomialPowers one mul using (restrict-binomial)
open Ops K.commutativeSemiring using (power)
import Arithmetic.SquareActionLead R as Lead
import Arithmetic.SquareActionCollapse R as Collapse

module At (as : List K.Carrier) (sep : Sep as) (n : ℕ)
          (r : Fin (length as)) (er : toℕ r ≡ 2 * n)
          (enough : 4 * n < length as) (w : Weight (ℕ × ℕ)) where
  private
    module X = Collapse.At as sep n r er enough w
    module Y = Lead.At as sep n r er enough w
  open X using (q; C; S; maps)

  restricted : ∀ k →
    Restricts (⟨ choose ((k * cutoff n) + 4) 4 ⟩⊗ power (S C) k) (power (U {q}) k)
  restricted k = restrict-binomial maps (S C) (U {q}) Y.leading k
