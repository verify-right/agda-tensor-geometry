{-# OPTIONS --safe --without-K #-}
-- `WidthColOff.OpenFacts` at `Rad`: `AddPoint`, `Sub`, `PricesT` and `ConverseT` for the width wL.
-- Proved for any ordered domain and applied to `Rad` last, so that Agda does not unfold `Rad` when it compares types.
open import Arithmetic.A10Limit using (HasRoots)
open import Arithmetic.NoInfinitesimals using (NoInfinitesimals)
open import Arithmetic.OrderedDomain using (OrderedDomain)
open import Arithmetic.OrderedDomainLength using (Embedding; module Lengths)
open import Arithmetic.RadicalUnion using (Rad; Rad-embedding)
open import Arithmetic.RadicalUnionRoots using (rad-total-length; rad-noinf; rad-hasRoots)
open import Data.List.Base using (List)
open import Data.Product.Base using (Σ; _,_)
open import Data.Rational.Base using (ℚ; 0ℚ) renaming (_<_ to _<ℚ_)
open import Arithmetic.ProjectionChain using (Vec)
import Arithmetic.OpenFactsConverse as OC
import Arithmetic.OpenFactsPrices as OP
import Arithmetic.OpenFactsSubAdd as OSA
import Arithmetic.WidthColOff as WCO

module Arithmetic.OpenFactsRad (cx cy ρ : ℚ) (0<ρ : 0ℚ <ℚ ρ) (x : Vec) (xs : List Vec) where

module General (M : OrderedDomain) (EM : Embedding M)
  (NI : NoInfinitesimals (Lengths.group M EM) (Embedding.ι EM)) (hr : HasRoots M EM)
  (total : ∀ v → Σ (OrderedDomain.Carrier M) (Lengths.IsLenK M EM v)) where
  private
    AP : OSA.General.AddPoint M EM total
    AP = OSA.General.addPoint M EM total

    SB : OSA.General.Sub M EM total
    SB = OSA.General.sub M EM total

  openFacts : WCO.OpenFacts M EM NI hr total cx cy ρ 0<ρ x xs
  openFacts = AP , SB , OP.General.prices M EM total AP SB , OC.General.converse M EM total AP SB

openFacts-Rad : WCO.OpenFacts Rad Rad-embedding rad-noinf rad-hasRoots rad-total-length cx cy ρ 0<ρ x xs
openFacts-Rad = General.openFacts Rad Rad-embedding rad-noinf rad-hasRoots rad-total-length
