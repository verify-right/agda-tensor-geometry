{-# OPTIONS --safe --without-K #-}
-- Block decomposition of a power of a direct sum, by selector restrictions in both directions:
--
--     (X ⊕ X′)ⁿ  ≈  ⊕ⱼ₌₀ⁿ C(n,j) · (Xʲ ⊗ X′ⁿ⁻ʲ).
--
-- The summands have leg sizes dʲ·eⁿ⁻ʲ that depend on j, so the sum is over a vector of `Stage`s
-- (`sumV`, whose shape is computed by `sS`) and not over a family of one shape (`dsumF`).
-- Both restrictions are selector restrictions, hence of height 0.
--
-- Assembled from `power-to-G`, `G-to-power` (the Pascal triangle Gₙ of stages is equivalent to the power) and
-- `G≈copies` (row n of the triangle is equivalent to the target row).
module Arithmetic.DyadicRestrictionBlockDecomposition where

open import Arithmetic.HeightBoundedRestrictionEntry using (CS)
open import Arithmetic.DyadicRestrictionCoc using (SelRestricts; SelRestricts-trans)
open import Arithmetic.DyadicRestrictionPowerDirect2 using (Stage; stage)
open import Arithmetic.DyadicRestrictionPascal using (sumV)
open import Arithmetic.DyadicRestrictionPascal2 using (_≈ₛ_; fwd; bwd; power-to-G; G-to-power)
open import Arithmetic.DyadicRestrictionPascalCopies using (module Rows)
open import Data.Nat.Base using (ℕ; _+_)
open import Tensor.Finite CS
open import Tensor.Legwise using (Zip; module Ops)
open Ops CS using (direct; power)

module _ {ds es fs} (z : Zip _+_ ds es fs) (X : Tensor ds) (X′ : Tensor es) where
  open Rows z X X′ using (G≈copies; trow)

  -- (X ⊕ X′)ⁿ ⪰ ⊕ⱼ C(n,j) · Xʲ ⊗ X′ⁿ⁻ʲ
  power-to-blocks : ∀ n → SelRestricts (power (direct z X X′) n) (Stage.tens (sumV (trow n n 0)))
  power-to-blocks n = SelRestricts-trans (power-to-G z X X′ n) (_≈ₛ_.fwd (G≈copies n))

  -- ⊕ⱼ C(n,j) · Xʲ ⊗ X′ⁿ⁻ʲ ⪰ (X ⊕ X′)ⁿ
  blocks-to-power : ∀ n → SelRestricts (Stage.tens (sumV (trow n n 0))) (power (direct z X X′) n)
  blocks-to-power n = SelRestricts-trans (_≈ₛ_.bwd (G≈copies n)) (G-to-power z X X′ n)
