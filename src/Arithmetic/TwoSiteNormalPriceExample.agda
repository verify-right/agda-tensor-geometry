{-# OPTIONS --safe --without-K #-}
-- The price of the original 2×3 rank-1 corner of TwoSiteSplitFactorsExample,
-- transported from Arithmetic.TwoSiteNormalPrice. Its second row is zero at
-- every column, by refl. Against an arbitrary normalized price of arity 2,
-- the price of that original matrix is one unit (the rank).
module Arithmetic.TwoSiteNormalPriceExample where

open import Data.Nat.Base using (z≤n; s≤s)
open import Data.Fin.Base using (zero; suc)
open import Data.Nat.Properties using (+-*-commutativeSemiring)
open import Level using (Level)
open import Algebra.Bundles using (CommutativeSemiring)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
import Arithmetic.TwoSiteSplitFactorsExample as E
open E.Rank1 using (P; Pinv; Q; Qinv; P-left; P-right; Q-left; Q-right; X; corner)

-- The second row of the original rank-1 corner is zero at every column.
zero-row : (j : _) → X (suc zero) j ≡ 0
zero-row zero          = refl
zero-row (suc zero)    = refl
zero-row (suc (suc zero)) = refl

module Check {cv ℓv o : Level}
  (Pr : CommutativeSemiring cv ℓv)
  (_≤ᵥ_ : CommutativeSemiring.Carrier Pr → CommutativeSemiring.Carrier Pr → Set o)
  where
  open import Arithmetic.NormalizedPrice +-*-commutativeSemiring Pr _≤ᵥ_ using (Normalized)
  open CommutativeSemiring Pr using (_≈_)
  import Arithmetic.TwoSiteNormalPrice +-*-commutativeSemiring Pr _≤ᵥ_ as NP

  module Apply
    (Priced : Normalized 2)
    (anti : ∀ {a b} → a ≤ᵥ b → b ≤ᵥ a → a ≈ b)
    where
    open NP.Transport (s≤s z≤n) (s≤s z≤n) P Pinv Q Qinv P-left P-right Q-left Q-right X corner Priced anti

    price-of-X = normal-price
