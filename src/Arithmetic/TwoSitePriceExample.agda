{-# OPTIONS --safe --without-K #-}
-- The 2×3 rank-1 factors of TwoSiteNormalFormExample. The identity entry at
-- the corner is 1, and it agrees with the shared-wire tensor of width 1.
-- The price statements are checked against an arbitrary normalized price of
-- arity 2: the grouped matrix is one unit, and the zero tensor is zero.
module Arithmetic.TwoSitePriceExample where

open import Data.Nat.Base using (NonZero; _≤_)
open import Data.Fin.Base using (zero; suc)
open import Data.Nat.Properties using (+-*-commutativeSemiring)
open import Data.List.Base using ([] ; _∷_)
open import Data.Product.Base using (_,_)
open import Data.Unit.Base using (tt)
open import Level using (Level)
open import Algebra.Bundles using (CommutativeSemiring)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Algebra.Bundles using (module CommutativeSemiring)
open CommutativeSemiring +-*-commutativeSemiring using (semiring)
open import Matrix.Base semiring using (Matrix; _·_; _≋_; I)
open import Tensor.Zero +-*-commutativeSemiring using (Z; IsZero)
import Arithmetic.TwoSiteNormalForm +-*-commutativeSemiring as T
import Arithmetic.TwoSitePrice +-*-commutativeSemiring +-*-commutativeSemiring _≤_ as P

U : Matrix 2 1
U zero          zero = 1
U (suc zero)    zero = 0

L : Matrix 1 2
L zero zero       = 1
L zero (suc zero) = 0

Vt : Matrix 1 3
Vt zero zero             = 1
Vt zero (suc zero)       = 0
Vt zero (suc (suc zero)) = 0

R : Matrix 3 1
R zero                zero = 1
R (suc zero)          zero = 0
R (suc (suc zero))    zero = 0

leftInv : L · U ≋ I
leftInv zero zero = refl

rightInv : Vt · R ≋ I
rightInv zero zero = refl

corner : T.idTensor {1} (zero , zero , tt) ≡ 1
corner = refl

matched = P.identity-match {1} {1} {1} zero zero

module Check {c ℓ o : Level}
  (V : CommutativeSemiring c ℓ)
  (_≤ᵥ_ : CommutativeSemiring.Carrier V → CommutativeSemiring.Carrier V → Set o)
  where
  open CommutativeSemiring V renaming (semiring to priceSemiring; refl to ≈-refl)
  open import Algebra.Properties.Semiring.Mult priceSemiring using (_×_)
  open import Arithmetic.NormalizedPrice +-*-commutativeSemiring V _≤ᵥ_ using (Normalized)

  module Apply
    (Priced : Normalized 2)
    (anti : ∀ {a b} → a ≤ᵥ b → b ≤ᵥ a → a ≈ b)
    (cancel : ∀ {k a b} → NonZero k → k × a ≈ k × b → a ≈ b)
    where
    import Arithmetic.TwoSitePrice +-*-commutativeSemiring V _≤ᵥ_ as S
    open S.Valuation Priced anti
    open Factors U Vt L R leftInv rightInv
    open ByWidth cancel

    rank = grouped
    once = unscale 1 (scaled 1)

    blank : IsZero (Z (2 ∷ 3 ∷ []))
    blank _ = refl

    zero-price = zero-approximant (Z (2 ∷ 3 ∷ [])) blank
