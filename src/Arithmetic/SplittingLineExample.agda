{-# OPTIONS --safe --without-K #-}
-- Computed check for Arithmetic.SplittingLine on the unit square corners
-- a = (0,0), b = (1,0), c = (0,1), d = (1,1): the chosen line is the
-- anti-diagonal through b and c, which separates a from d.
module Arithmetic.SplittingLineExample where

open import Arithmetic.SplittingLine
open import Arithmetic.Orientation
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Integer.Base using (+_)
open import Data.Product.Base using (_×_; _,_)
open import Data.Rational.Base using (ℚ; 0ℚ; _/_; _<_)
import Data.Rational.Properties as Q
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl)

one : ℚ
one = (+ 1) / 1

a b c d : ℚ × ℚ
a = 0ℚ , 0ℚ
b = one , 0ℚ
c = 0ℚ , one
d = one , one

nz : orient a b c ≢ 0ℚ
nz ()

da : d ≢ a
da ()
db : d ≢ b
db ()
dc : d ≢ c
dc ()

result : SplitLine (quad a b c d)
result = split4 a b c d nz da db dc

line-start line-end : Fin 4
line-start = SplitLine.i result
line-end = SplitLine.j result

-- The splitting line runs through b (index 1) and c (index 2).
line-start-is-b : line-start ≡ suc {n = 3} zero
line-start-is-b = refl

line-end-is-c : line-end ≡ suc {n = 3} (suc zero)
line-end-is-c = refl
