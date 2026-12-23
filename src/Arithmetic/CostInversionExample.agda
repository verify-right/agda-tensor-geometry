{-# OPTIONS --safe --without-K #-}
-- Re-exports the worked collision and recovery examples of `Arithmetic.CostInversion`.
module Arithmetic.CostInversionExample where

open import Arithmetic.CostInversion using (single-cost-collision; mass-separates; recovered) public
