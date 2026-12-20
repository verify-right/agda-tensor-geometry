{-# OPTIONS --safe --without-K #-}
-- Executable sanity check for Arithmetic.SignTermCount: with m = 2 copies, cn = 3 multiplier bits,
-- Kn = 1 (window size 2*1+1 = 3) and d = 2 local maps, the term count is 2 * 3 * 3 * 3 = 54, and
-- `encodeTerm`/`decodeTerm` round-trip on a sample index.
module Arithmetic.SignTermCountExample where

open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Vec.Base using ([]; _∷_)
open import Data.Product.Base using (_,_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Arithmetic.SignTermCount using (TermIndex; cardinality; encodeTerm; decodeTerm; decodeTerm-encodeTerm)

m cn Kn d : ℕ
m = 2
cn = 3
Kn = 1
d = 2

_ : cardinality m cn Kn d ≡ 54
_ = refl

sample : TermIndex m cn Kn d
sample = suc zero , suc (suc zero) , (suc (suc zero) ∷ zero ∷ [])

_ : decodeTerm m cn Kn d (encodeTerm m cn Kn d sample) ≡ sample
_ = decodeTerm-encodeTerm m cn Kn d sample
