{-# OPTIONS --safe --without-K #-}
-- Shapes with a fixed number n of legs are vectors of dimensions; the canonical `Zip` of two
-- such shapes combines the dimensions leg by leg.
module Arithmetic.LegZip where

open import Data.Nat.Base using (ℕ; suc)
open import Data.Vec.Base using (Vec; []; _∷_; toList; zipWith; replicate)
open import Tensor.Legwise using (Zip; end; leg)

zipV : ∀ {n} (op : ℕ → ℕ → ℕ) (v w : Vec ℕ n) → Zip op (toList v) (toList w) (toList (zipWith op v w))
zipV op [] [] = end
zipV op (d ∷ v) (e ∷ w) = leg (zipV op v w)
