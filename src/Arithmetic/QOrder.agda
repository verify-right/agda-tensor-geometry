{-# OPTIONS --safe --without-K #-}
-- Sign rules for products of rationals, shared by the cube modules.
module Arithmetic.QOrder where

open import Data.Rational.Base as Q using (ℚ; 0ℚ; _*_; _<_; positive; negative)
import Data.Rational.Properties as R

pos-mul : ∀ {a b} → 0ℚ < a → 0ℚ < b → 0ℚ < a * b
pos-mul {a} {b} pa pb = R.positive⁻¹ (a * b) {{R.pos*pos⇒pos a {{positive pa}} b {{positive pb}}}}

neg-mul : ∀ {a b} → a < 0ℚ → b < 0ℚ → 0ℚ < a * b
neg-mul {a} {b} na nb = R.positive⁻¹ (a * b) {{R.neg*neg⇒pos a {{negative na}} b {{negative nb}}}}
