{-# OPTIONS --safe --without-K #-}
-- Non-collinear A.10 in Rad: Arithmetic.A10EdgeTotal at M := Rad.
--
-- Eto, The Integers We Thought We Knew, Lemma A.10:
-- https://hexagonmath.org/pdf/2612.04265v1#page=45
--
-- Carrier hypotheses are discharged by Arithmetic.RadicalUnionRoots (`rad-noinf`,
-- `rad-hasRoots`, `rad-total-length`). `a10-rad-edge` has the hypotheses of
-- A10EdgeTotal.Edge: ListPrice δL, EdgeCutLists.Over.Hyp, mono-empty, wire.
module Arithmetic.A10RadEdge where

open import Arithmetic.RadicalUnion using (Rad; Rad-embedding)
open import Arithmetic.RadicalUnionRoots using (rad-hasRoots; rad-noinf; rad-total-length)

import Arithmetic.A10EdgeTotal as T
open T Rad Rad-embedding rad-noinf rad-hasRoots rad-total-length public
