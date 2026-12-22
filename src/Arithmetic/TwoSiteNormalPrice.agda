{-# OPTIONS --safe --without-K #-}
-- Price of the original matrix behind a two-site rank factorization.
--
-- Arithmetic.TwoSiteSplitFactors.Factors builds U, V, L, Rgt from invertible
-- row and column transformations to a rectangular identity block, and
-- proves X ≋ U · V for the original matrix X. Read as tensors of arity 2,
-- X and U · V agree entrywise, so the price congruence of
-- Arithmetic.NormalizedPrice (`congruent`) identifies their prices. Combined
-- with Arithmetic.TwoSitePrice.Valuation.Factors.grouped, the price of X is
-- r copies of the unit, where r is the rank witnessed by the factorization.
--
-- Eto, Proposition 5.5. https://hexagonmath.org/pdf/2612.04265v1#page=22
open import Algebra.Bundles using (CommutativeSemiring)
module Arithmetic.TwoSiteNormalPrice
  {c e p r ℓo} (K : CommutativeSemiring c e)
  (V : CommutativeSemiring p r)
  (_≤_ : CommutativeSemiring.Carrier V → CommutativeSemiring.Carrier V → Set ℓo) where

open import Data.Nat.Base using (ℕ) renaming (_≤_ to _≤ℕ_)
open import Data.List.Base using ([] ; _∷_)
open import Data.Product.Base using (_,_)
open import Data.Unit.Base using (tt)
open import Relation.Binary.PropositionalEquality using (refl)
open import Matrix.Base (CommutativeSemiring.semiring K) using (Matrix; _·_; _≋_; I)
import Tensor.Finite K as TF
open TF using (_≈ᵗ_)
import Arithmetic.TwoSiteNormalForm K as NF
open import Arithmetic.NormalizedPrice K V _≤_ using (Normalized; module Laws)
import Arithmetic.TwoSiteSplitFactors K as SF
import Arithmetic.TwoSitePrice K V _≤_ as TP
open import Algebra.Properties.Semiring.Mult (CommutativeSemiring.semiring V)
  using (_×_; ×-congʳ)

module VV = CommutativeSemiring V

module Transport {m n r : ℕ} (r≤m : r ≤ℕ m) (r≤n : r ≤ℕ n)
  (P Pinv : Matrix m m) (Q Qinv : Matrix n n)
  (P-left  : Pinv · P ≋ I) (P-right : P · Pinv ≋ I)
  (Q-left  : Qinv · Q ≋ I) (Q-right : Q · Qinv ≋ I)
  (X : Matrix m n) (corner : P · X · Q ≋ SF.block r≤m r≤n)
  (Pn : Normalized 2)
  (anti : ∀ {a b} → a ≤ b → b ≤ a → VV._≈_ a b)
  where

  open SF.Factors r≤m r≤n P Pinv Q Qinv P-left P-right Q-left Q-right X corner
    renaming (V to Vmat)
  open Normalized Pn using (price)
  open Laws Pn anti using (congruent)
  open TP.Valuation Pn anti using (module Factors)
  open NF.Factors U Vmat L Rgt leftInv rightInv using () renaming (X to UV)
  open Factors U Vmat L Rgt leftInv rightInv using (grouped)

  -- X and U · V agree entrywise, by `factors`.
  same : NF.asTensor X ≈ᵗ NF.asTensor UV
  same (i , j , tt) = factors i j

  -- The transported price. The width r stays a separate parameter: no
  -- cancellation of a scaled comparison is performed here.
  normal-price : VV._≈_ (price (NF.asTensor X)) (r × VV.1#)
  normal-price = VV.trans (congruent refl same) grouped

  -- Scaling by an arbitrary k, including zero. Cancelling k is not assumed.
  scaled : ∀ k → VV._≈_ (k × price (NF.asTensor X)) (k × (r × VV.1#))
  scaled k = ×-congʳ k normal-price
