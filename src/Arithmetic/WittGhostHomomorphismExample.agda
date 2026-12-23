{-# OPTIONS --safe --without-K #-}
-- p = 2, K = 3: the statements of `Arithmetic.WittGhostHomomorphism` at the first three ghost components.
-- The polynomials S_i, P_i are not normalised here (they are large); only the instantiation is checked.
module Arithmetic.WittGhostHomomorphismExample where

open import Data.Nat.Base using (ℕ)
open import Data.Nat.Primality using (Prime; prime?)
open import Relation.Nullary.Decidable using (True; toWitness)

prime-2 : Prime 2
prime-2 = toWitness {a? = prime? 2} _

import Arithmetic.WittGhostHomomorphism 3 1 prime-2 as W
_ = W.theta-additive
_ = W.theta-multiplicative
