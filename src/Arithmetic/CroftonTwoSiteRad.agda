{-# OPTIONS --safe --without-K #-}
-- The two-site price with coefficients in the fractions over Rad, the ordered
-- domain of iterated square roots (Arithmetic.RadicalUnion). Every rational
-- vector v has a length in Rad (`rad-total-length v`), so no length is assumed:
--
--   two-site-price-rad   price-rad rk (p ∷ q ∷ []) ≋ (r , fr ‖p−q‖) ∷ []
--
-- for rational sites p ≠ q and rk {p} = rk {q} = r. The names are instances of
-- Arithmetic.CroftonTwoSitePrice, which contains the statement and the proof.
module Arithmetic.CroftonTwoSiteRad where

import Arithmetic.CroftonTwoSitePrice as TP
open import Arithmetic.RadicalUnion using (Rad; Rad-embedding)
open import Arithmetic.RadicalUnionRoots using (rad-total-length)

open TP.WithTotal Rad Rad-embedding rad-total-length public
  using () renaming (price to price-rad; two-site-price-total to two-site-price-rad)
