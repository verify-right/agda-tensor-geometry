{-# OPTIONS --safe --without-K #-}
-- Computed check for Arithmetic.CauchySchwarz: v = (3,4) and w = (6,8) are
-- parallel, and v·w = 5 · 10 = ‖v‖‖w‖.
module Arithmetic.CauchySchwarzExample where

open import Arithmetic.CauchySchwarz
open import Arithmetic.EuclidLength using (dot; norm²; IsLength)
open import Arithmetic.ProjectionChain using (cross)
open import Data.Integer.Base using (+_)
open import Data.Nat.Base using (ℕ)
open import Data.Product.Base using (_×_; _,_)
open import Data.Rational.Base using (ℚ; 0ℚ; _/_; _*_)
import Data.Rational.Properties as Q
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

q : ℕ → ℚ
q n = (+ n) / 1

v w : ℚ × ℚ
v = q 3 , q 4
w = q 6 , q 8

len5 : IsLength v (q 5)
len5 = record { nonneg = Q.nonNegative⁻¹ (q 5) ; square = refl }

len10 : IsLength w (q 10)
len10 = record { nonneg = Q.nonNegative⁻¹ (q 10) ; square = refl }

parallel : cross v w ≡ 0ℚ
parallel = refl

equality : dot v w ≡ q 5 * q 10
equality = parallel⇒eq-length len5 len10 parallel (Q.nonNegative⁻¹ (dot v w))

recover : cross v w ≡ 0ℚ
recover = eq-length⇒parallel len5 len10 equality
