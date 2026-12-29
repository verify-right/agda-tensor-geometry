{-# OPTIONS --safe --without-K #-}
-- Every asymptotic price is at least 0, for an arbitrary base class.
--
-- A price is a triple (p , q , nq p ≤ nq (suc q) * u) together with an asymptotic
-- comparison.  nq p is nonnegative and nq (suc q) is positive, so cancelling that
-- factor gives 0 ≤ u.  The argument uses only this triple and NatLemmas of the
-- multiplicative monoid; it does not use the base class.  Algebra.AsymptoticNatCastLowerBound.price-nonneg
-- is the same fact at the fixed base natCast 2.
open import Algebra.Bundles using (CommutativeSemiring)
open import Algebra.StrassenPreorder using (IsStrassenPreorder)
open import Relation.Binary.Core using (Rel)

module Algebra.AsymptoticPriceNonneg {c ℓ ℓ′} (R : CommutativeSemiring c ℓ)
  {_≲_ : Rel (CommutativeSemiring.Carrier R) ℓ′}
  (S : IsStrassenPreorder R _≲_)
  (κ : CommutativeSemiring.Carrier R) where

open import Algebra.AsymptoticCostRelation using (module NatLemmas; asymptoticCost)
open import Algebra.CostSaturation using (CostRelation)
open import Data.Nat.Base using (ℕ; suc)
open import Data.Product.Base using (_,_)
open import Data.Rational.Base as ℚ using (ℚ; 0ℚ; 1ℚ; Positive)
import Data.Rational.Properties as QP
open import Data.Rational.Properties using (*-cancelˡ-≤-pos)

open CommutativeSemiring R using (*-commutativeMonoid)
open CostRelation (asymptoticCost R S κ) using () renaming (C to Price)
open NatLemmas *-commutativeMonoid using (nq; nq-nn)

private
  nq-pos : ∀ (q : ℕ) → Positive (nq (suc q))
  nq-pos q = QP.pos+nonNeg⇒pos 1ℚ (nq q) {{nq-nn q}}

-- Every price is nonnegative.
price-nonneg : ∀ {x u} → Price x u → 0ℚ ℚ.≤ u
price-nonneg {u = u} (p , q , le , _) = *-cancelˡ-≤-pos {0ℚ} {u} (nq (suc q)) {{nq-pos q}}
  (QP.≤-trans (QP.≤-reflexive (QP.*-zeroʳ (nq (suc q)))) (QP.≤-trans (QP.nonNegative⁻¹ (nq p) {{nq-nn p}}) le))
