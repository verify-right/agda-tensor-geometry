{-# OPTIONS --safe --without-K #-}
-- `Arithmetic.SquareDiagonalSplit` over ℕ at q = 2. A fully matched pair of q-letter copies gives a matched
-- index of `SquarePairedTarget.U`, value 1; a secondary mismatch on the a-copy, with matching primary labels
-- and a matched b-copy, gives value 0.
module Arithmetic.SquareDiagonalSplitExample where

open import Data.Nat.Properties using (+-*-semiring)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Product.Base using (_,_)
open import Data.Unit.Base using (tt)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Arithmetic.SquarePairedTarget +-*-semiring using (U)
open import Arithmetic.SquareDiagonalSplit +-*-semiring using (transport)

-- Both copies fully matched: primary and secondary labels agree on each pair.
matched : U {2} (transport 2 ((zero , zero , suc zero , suc zero , zero , tt) ,
                               (zero , zero , zero , zero , zero , tt))) ≡ 1
matched = refl

-- The a-copy's primary labels agree (both 0) but its secondary labels differ (0 and 1); the b-copy matches.
mismatch : U {2} (transport 2 ((zero , zero , zero , suc zero , zero , tt) ,
                                (zero , zero , zero , zero , zero , tt))) ≡ 0
mismatch = refl
