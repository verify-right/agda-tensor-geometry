{-# OPTIONS --safe --without-K #-}
-- Collinear comparison of Arithmetic.A10FlatGen at M := Rad.
--
-- Eto, The Integers We Thought We Knew, Lemma A.10:
-- https://hexagonmath.org/pdf/2612.04265v1#page=45
module Arithmetic.A10FlatRad where

open import Arithmetic.RadicalUnion using (Rad; Rad-embedding)
open import Arithmetic.RadicalUnionRoots using (rad-total-length)

import Arithmetic.A10FlatGen as T
open T Rad Rad-embedding rad-total-length public
