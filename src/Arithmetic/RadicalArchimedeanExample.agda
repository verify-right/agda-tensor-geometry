{-# OPTIONS --safe --without-K #-}
-- Example: the Archimedean comparison of Arithmetic.LinearOverhead holds in
-- the additive monoid of K = ℚ[√5][√2] (Arithmetic.RadicalTowerOrderExample).
module Arithmetic.RadicalArchimedeanExample where

open import Arithmetic.RadicalArchimedean using (tower-archimedean; module Over)
open import Arithmetic.RadicalTowerOrder using (Level)
open import Arithmetic.RadicalTowerOrderExample using (T; good)
open import Data.List.Base using ([]; _∷_)

archimedean-ℚ√5√2 : Over.Archimedean (Level.K T) (Level.embedding T)
archimedean-ℚ√5√2 = tower-archimedean _ good
