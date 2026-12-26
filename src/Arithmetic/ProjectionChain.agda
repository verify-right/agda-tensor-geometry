{-# OPTIONS --safe --without-K #-}
-- Arithmetic.ProjectionChainOver for K = ℚ, with the standard library's order and absolute value.
module Arithmetic.ProjectionChain where

open import Arithmetic.RationalOperations using (ℚ-operations)
open import Arithmetic.RationalOrderedDomain using (ℚ-domain)
open import Arithmetic.ProjectionChainOver ℚ-domain ℚ-operations public
