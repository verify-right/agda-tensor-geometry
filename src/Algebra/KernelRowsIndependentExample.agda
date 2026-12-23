{-# OPTIONS --safe --without-K #-}
-- Independence of kernel rows, instantiated at the 2×2×1 margin matrix, where D has no zero row:
-- the hypothesis `ZeroRow i` is then absurd, so the statement is vacuous; the instance checks that the
-- theorem applies to a concrete Smith certificate. See `Algebra.TripartiteRankExample` for 2×2×2.
module Algebra.KernelRowsIndependentExample where

import Algebra.TripartiteRank 2 2 1 as R
_ = R.basis-independent
