{-# OPTIONS --safe --without-K #-}
-- 2×2×1: the margins force every table to vanish (no 2-cycles, (a−1)(b−1)(c−1) = 0), so the Smith
-- diagonal of the 4×8 margin matrix has no zero row: nullity = 0.
-- The 2×2×2 case (nullity 1, the parity table) is correct mathematically but its Smith form of the
-- 8×12 matrix is too slow to evaluate by normalisation in the type checker.
module Algebra.TripartiteSmithExample where

open import Relation.Binary.PropositionalEquality using (_≡_; refl)
import Algebra.TripartiteSmith as TS
open TS 2 2 1

_ : nullity ≡ 0
_ = refl
