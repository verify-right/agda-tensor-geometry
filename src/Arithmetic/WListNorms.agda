{-# OPTIONS --safe --without-K #-}
-- ℓ¹ and ℓ^∞: one-point submodularity of the hull-polygon width and `ListPrice wL`,
-- from Arithmetic.WListDir with the weights D¹ and D∞ of Arithmetic.WeightedAbsLength.
module Arithmetic.WListNorms where

open import Arithmetic.WeightedAbsLength using (D¹; D∞; nn¹; nn∞)

open import Arithmetic.WListDir D¹ nn¹ using () renaming (PairL to PairL-ℓ¹; ListPrice-wL to ListPrice-ℓ¹; wL≡wDir to wL≡wDir-ℓ¹)
open import Arithmetic.WListDir D∞ nn∞ using () renaming (PairL to PairL-ℓ∞; ListPrice-wL to ListPrice-ℓ∞; wL≡wDir to wL≡wDir-ℓ∞)
