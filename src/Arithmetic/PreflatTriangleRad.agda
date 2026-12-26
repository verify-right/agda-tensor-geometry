{-# OPTIONS --safe --without-K #-}
-- The generic Lemma A.5 module of `PreflatTriangleGeneric` instantiated at G = fracOrdered Rad
-- with the Crofton wire data of `GeomWiringRad`. Only the group-level module application is
-- exported here; the application to `GeomWiringRad.croftonPreflat-Rad` is not (see below).
--
-- Status. Checking `GW.croftonPreflat-Rad : Over.Preflat vecMonoid … len` against the same type spelled
-- with `PV.vecMonoid` etc. at the concrete G takes minutes (more than 17 s in a single definition `conv`, killed
-- by the 60 s module limit); the type is identical up to unfolding of the private module `OverG` in
-- `PreflatCroftonInstance`. The Archimedean hypothesis `Arch` of the vector monoid is a further open input.
module Arithmetic.PreflatTriangleRad where

import Arithmetic.PreflatTriangleGeneric as PTG
import Arithmetic.GeomWiringRad as GW
open import Arithmetic.FracOrderedGroup using (fracOrdered)
open import Arithmetic.RadicalUnion using (Rad; Rad-embedding)

module AtRad = PTG.Generic.Pf (fracOrdered Rad Rad-embedding)
  GW.Crofton.wirePlace GW.Crofton.wireT GW.Crofton.len
