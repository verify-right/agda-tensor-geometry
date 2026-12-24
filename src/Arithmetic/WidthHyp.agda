{-# OPTIONS --safe --without-K #-}
-- The hypotheses `A9Induction.Over‴.Hyp‴` of Lemma A.10 for the price δL = wL, over an arbitrary length structure.
--
-- Eto, The Integers We Thought We Knew, Lemmas A.8-A.10:
-- https://hexagonmath.org/pdf/2612.04265v1#page=45
--
-- The leaf law holds by `WidthPriceHyps.leaf` and the crossing edges by `EdgeCutCrossingEdge.crossing-edge`.
-- The Euclidean price laws and converse laws of wL are assumed (`PricesT`, `ConverseT`).
-- They are opaque, and `hyp-wL` is stated here rather than at the concrete tower, so that clients do not
-- normalise the record fields.
open import Arithmetic.ConvexSplit using (Point)
open import Arithmetic.Halving using (DistribOverSum)
open import Arithmetic.LengthHomogeneity using (Homogeneous)
open import Arithmetic.LengthLaws using (LengthLaws)
open import Arithmetic.OrderedGroup using (OrderedAbelianGroup; Scaling)
open import Data.Product.Base using (∃)
open import Level using () renaming (zero to lzero)
module Arithmetic.WidthHyp
  (G : OrderedAbelianGroup lzero lzero) (L : LengthLaws G) (S : Scaling G)
  (D : DistribOverSum G S) (H : Homogeneous G L S)
  (ℓ : Point → OrderedAbelianGroup.Carrier G) (isℓ : ∀ e → LengthLaws.IsLen L e (ℓ e))
  (total : ∀ v → ∃ λ a → LengthLaws.IsLen L v a) where

open import Arithmetic.A9Induction using (module Over‴)
open import Arithmetic.EdgeCutCrossingEdge using (crossing-edge)
open import Arithmetic.EdgeCutNodeHyp using (module Node)
import Arithmetic.WidthPriceHyps G L S D H ℓ isℓ total as WPH
import Arithmetic.WListPrice G L S D H ℓ isℓ as WP

module _ (AP : WP.AddPoint) (SB : WP.Sub) where
  private
    lp = WP.wList-ListPrice AP SB
    module Nd = Node G L S D H ℓ isℓ total WP.wL lp

  opaque
    PricesT : Set
    PricesT = ∀ W → Nd.PL.EuclideanPriceLaws W

    ConverseT : Set
    ConverseT = ∀ W → Nd.PriceConverseLaws W

  opaque
    unfolding PricesT ConverseT
    hyp-wL : PricesT → ConverseT → Over‴.Hyp‴ G L S D H ℓ isℓ total WP.wL lp
    hyp-wL pr cv = record
      { leaf = record { triple = WPH.leaf AP SB }
      ; prices = pr
      ; converse = cv
      ; edges = λ p q {Z} a∈ a⁺ b∈ b⁻ ip iq p≢q → crossing-edge p q Z a∈ a⁺ b∈ b⁻ ip iq p≢q
      }
