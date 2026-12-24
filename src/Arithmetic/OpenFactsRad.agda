{-# OPTIONS --safe --without-K #-}
-- `WidthColOff.OpenFacts` at `Rad`: `AddPoint`, `Sub`, `PricesT` and `ConverseT` for the width wL.
open import Arithmetic.RadicalUnion using (Rad; Rad-embedding)
open import Arithmetic.RadicalUnionRoots using (rad-total-length; rad-noinf; rad-hasRoots)
open import Data.List.Base using (List)
open import Data.Product.Base using (_,_)
open import Data.Rational.Base using (ℚ; 0ℚ) renaming (_<_ to _<ℚ_)
open import Arithmetic.ProjectionChain using (Vec)
import Arithmetic.OpenFactsConverse as OC
import Arithmetic.OpenFactsPrices as OP
import Arithmetic.OpenFactsSubAdd as OSA
import Arithmetic.WidthColOff as WCO

module Arithmetic.OpenFactsRad (cx cy ρ : ℚ) (0<ρ : 0ℚ <ℚ ρ) (x : Vec) (xs : List Vec) where

openFacts-Rad : WCO.OpenFacts Rad Rad-embedding rad-noinf rad-hasRoots rad-total-length cx cy ρ 0<ρ x xs
openFacts-Rad =
  OSA.openFacts-AddPoint , OSA.openFacts-Sub ,
  OP.openFacts-Prices OSA.openFacts-AddPoint OSA.openFacts-Sub ,
  OC.openFacts-Converse OSA.openFacts-AddPoint OSA.openFacts-Sub
