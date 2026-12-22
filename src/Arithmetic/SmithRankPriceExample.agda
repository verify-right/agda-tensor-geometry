{-# OPTIONS --safe --without-K #-}
-- `Arithmetic.SmithRankPrice` on the 1×1 zero matrix.
--
-- The zero matrix is already in Smith form through the `zeros` constructor, so
-- its Smith result is written by hand and no Smith computation runs here. That
-- derivation contains no `pivot`, so the rank is 0 by `refl`, and the price
-- statement of `Price.Of.rank-price` is the rank-zero case: against an
-- arbitrary normalized price of arity 2 with an antisymmetric comparison, the
-- price of the rational image is 0 × 1#.
--
-- A Smith result of positive rank stays a hypothesis: ι (+ suc d) is defined by
-- normalizing a quotient, so its reciprocal does not reduce to a literal and no
-- numeric price is claimed for it.
module Arithmetic.SmithRankPriceExample where

open import Algebra.Bundles using (CommutativeRing; CommutativeSemiring)
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin; zero)
open import Data.Integer.Base using (ℤ; +_)
import Data.Integer.Properties as Z
open import Data.Rational.Base using (0ℚ)
import Data.Rational.Properties as Q
open import Level using (Level)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

import Matrix.Base (CommutativeRing.semiring Z.+-*-commutativeRing) as MZ
open import Matrix.Equivalence Z.+-*-commutativeRing using (Equivalent; invertible-I)
open import Integer.Smith using (Result; Smith; zeros)
open import Arithmetic.SmithChangeOfScalars using (ιM)
open import Arithmetic.SmithRankPrice using (QS; rank; rows; cols; module Price)
open import Arithmetic.TwoSiteSplitFactors QS using (block)

-- The 1×1 zero matrix, in Smith form with the trivial factorization I·A·I = A.
A : MZ.Matrix 1 1
A _ _ = + 0

trivial : Equivalent A A
trivial = record
  { left-factor = MZ.I
  ; right-factor = MZ.I
  ; left-invertible = invertible-I
  ; right-invertible = invertible-I
  ; certificate = MZ.≋-trans (MZ.·-identityʳ (MZ.I MZ.· A)) (MZ.·-identityˡ A)
  }

result : Result A
result = record { D = A ; equivalent = trivial ; normal = zeros A (λ i j → refl) }

-- No `pivot` in the derivation, so the pivot count is zero.
rank-zero : rank result ≡ 0
rank-zero = refl

-- The target of the composed sandwich. At rank zero `block` is the 1×1 zero
-- matrix, so the single entry is 0ℚ by computation.
block-entry : block (rows result) (cols result) zero zero ≡ 0ℚ
block-entry = refl

-- The price statement, against an arbitrary value semiring, normalized price of
-- arity 2 and antisymmetric comparison.
module Check {cv ℓv o : Level}
  (Pr : CommutativeSemiring cv ℓv)
  (_≤ᵥ_ : CommutativeSemiring.Carrier Pr → CommutativeSemiring.Carrier Pr → Set o)
  where
  open CommutativeSemiring Pr using (_≈_; 1#)
  open import Algebra.Properties.Semiring.Mult (CommutativeSemiring.semiring Pr)
    using (_×_)
  open import Arithmetic.NormalizedPrice QS Pr _≤ᵥ_ using (Normalized)
  import Arithmetic.TwoSiteNormalForm QS as NF
  module PR = Price Pr _≤ᵥ_

  module Apply
    (Priced : Normalized 2)
    (anti : ∀ {a b} → a ≤ᵥ b → b ≤ᵥ a → a ≈ b)
    where
    open Normalized Priced using (price)
    open PR.Of result Priced anti using (rank-price)

    -- The rank-zero case of `Price.Of.rank-price`.
    price-is-zero : price (NF.asTensor (ιM A)) ≈ (0 × 1#)
    price-is-zero = rank-price
