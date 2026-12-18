{-# OPTIONS --safe --without-K #-}
-- Chain normalisation in the divisor lattice of 12 (exponent vectors over the primes 2, 3).
-- 1 | 2 | 2 | 6 | 6 | 12 reduces to 1 | 2 | 6 | 12: repeated elements are removed.
module Presentation.ChainNormalFormExample where

open import Data.List.Base using (_∷_; [])
open import Data.Fin.Base using () renaming (zero to fz; suc to fs)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
import Lattice.ExponentVectors as E
open E 2 using (Exp; exponent-valuation; L)
import HN.ChainNormalForm L as CN
open CN.Core exponent-valuation using (normalize)

e1 e2 e6 e12 : Exp
e1 _ = 0
e2 fz = 1
e2 (fs fz) = 0
e6 _ = 1
e12 fz = 2
e12 (fs fz) = 1

example : normalize (e1 ∷ e2 ∷ e2 ∷ e6 ∷ e6 ∷ e12 ∷ []) ≡ e1 ∷ e2 ∷ e6 ∷ e12 ∷ []
example = refl
