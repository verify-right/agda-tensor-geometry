{-# OPTIONS --safe --without-K #-}
-- The paired target over ℕ. At q = 1 the only index is matched.
-- The first power there is 1, and the nonvanishing lemma applies.
module Arithmetic.SquareTargetAliveExample where

open import Algebra.Bundles using (CommutativeSemiring)
open import Data.Fin.Base using (zero)
open import Data.Nat.Properties using (+-*-commutativeSemiring; 1+n≢0; m*n≡0⇒m≡0∨n≡0)
open import Data.Product.Base using (proj₁; proj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Relation.Nullary using (¬_)
open import Tensor.Legwise using (module Ops)
open Ops +-*-commutativeSemiring using (power)
open import Arithmetic.SquarePairedTarget
  (CommutativeSemiring.semiring +-*-commutativeSemiring) using (U)
open import Arithmetic.SquareTargetAlive +-*-commutativeSemiring
  (1+n≢0 {0})
  (λ x y eq → m*n≡0⇒m≡0∨n≡0 x {y} eq)
  using (alive)

-- q = 1. The first power at the matched index is 1.
first : power (U {1}) 1 (proj₁ (alive {1} zero zero zero zero zero 0)) ≡ 1
first = refl

-- The same entry is not zero, by the lemma.
kept : ¬ (power (U {1}) 1 (proj₁ (alive {1} zero zero zero zero zero 0)) ≡ 0)
kept = proj₂ (alive {1} zero zero zero zero zero 0)
