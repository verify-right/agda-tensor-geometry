{-# OPTIONS --safe --without-K #-}
-- The width of the hull polygon as a price for Lemma A.10: monotone, with the wire law of the two far points.
--
-- The record is assembled here over an arbitrary ordered domain. At the concrete tower `Rad`, assembling it field by
-- field makes Agda compare unfolded lengths; applying `price-wL` does not.
open import Arithmetic.Halving using (DistribOverSum)
open import Arithmetic.OrderedDomain using (OrderedDomain)
open import Arithmetic.OrderedDomainLength using (Embedding; module Lengths)
open import Arithmetic.ProjectionChain using (Vec)
open import Data.Product.Base using (Σ)
open import Data.Rational.Base using (ℚ; 0ℚ) renaming (_<_ to _<ℚ_)

module Arithmetic.WidthPrice (M : OrderedDomain) (EM : Embedding M)
  (total : ∀ v → Σ (OrderedDomain.Carrier M) (Lengths.IsLenK M EM v))
  (D : DistribOverSum (Lengths.group M EM) (Lengths.scaling M EM))
  (ℓ : Vec → OrderedDomain.Carrier M) (isℓ : ∀ e → Lengths.IsLenK M EM e (ℓ e))
  (cx cy ρ : ℚ) (0<ρ : 0ℚ <ℚ ρ) where

open import Arithmetic.A10Trace using (farT⁺; farT⁺->)
open import Arithmetic.A6toA10 using (module Assemble)
import Arithmetic.WListPrice as WListPrice
import Arithmetic.WidthFlat as WidthFlat
import Data.Rational.Properties as Q

private
  module Len = Lengths M EM
  module WP = WListPrice Len.group Len.lengths Len.scaling D Len.homogeneous ℓ isℓ
  module WF = WidthFlat M EM total D ℓ isℓ cx cy ρ 0<ρ

price-wL : WP.AddPoint → WP.Sub → Assemble.Price M EM cx cy ρ 0<ρ
price-wL AP SB = record
  { price = WP.wL
  ; mono  = WF.mono-wL AP SB
  ; wire  = λ ε 0<ε → WF.wire-wL AP SB (farT⁺ ρ ε 0<ε)
      (Q.<⇒≤ (Q.<-trans 0<ρ (farT⁺-> ρ ε 0<ε 0<ρ)))
  }
