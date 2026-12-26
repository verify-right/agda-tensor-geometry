{-# OPTIONS --safe --without-K #-}
-- Instances at the carrier `Rad` (square roots of rationals, `RadicalUnion`).
--
--   croftonPreflat-Rad   the Crofton preflat of `PreflatCroftonInstance` with K = Rad and
--                        total lengths `RadicalUnionRoots.rad-total-length`; three-leg world
--                        over ℚ (k′ = 1, two legs).
module Arithmetic.GeomWiringRad where

open import Arithmetic.RadicalUnion using (Rad; Rad-embedding)
open import Arithmetic.RadicalUnionRoots using (rad-total-length)
open import Arithmetic.FracOrderedGroup using (fracOrdered)
import Arithmetic.PrimeVec as PV
import Arithmetic.PrimeVecCarrier as PC
import Arithmetic.PreflatCroftonInstance as PCI
import Arithmetic.PreflatPosition 2 as PPos
open import Arithmetic.ConvexSplit using (Point)
open import Data.Nat.Base using (suc)
open import Relation.Binary.Structures using (IsPartialOrder)

private
  G = fracOrdered Rad Rad-embedding
  module V = PV G
  module VC = PC G

module Crofton = PCI 1 Rad Rad-embedding rad-total-length

abstract
  croftonPreflat-Rad : Crofton.O.Preflat
  croftonPreflat-Rad = Crofton.croftonPreflat
