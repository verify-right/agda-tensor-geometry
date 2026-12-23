{-# OPTIONS --safe --without-K #-}
-- Flattening the point cut tree of Arithmetic.PointCutTreeExample.
--
-- The tree has three nodes with 5 + 3 + 3 = 11 listed points; after
-- deduplication the universe has the 5 original points, since the seam
-- points (0,0) and (2,2) were already sites. The root mask is full and
-- the flattened tree has the same shape as Arithmetic.CutTreeExample.
module Arithmetic.PointCutFlattenExample where

open import Arithmetic.PointCutTree
open import Arithmetic.PointCutTreeExample using (full; tree)
open import Arithmetic.PointCutFlatten
open import Arithmetic.PointUniverse using (maskOf)
open import Data.Fin.Subset using (inside; outside)
open import Data.List.Base using (length)
open import Data.Vec.Base using (_∷_; [])
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

open Universe tree

-- Deduplication leaves the five distinct points.
universe-size : size ≡ 5
universe-size = refl

-- The root list becomes the full mask over Fin 5.
root-mask : maskOf pts full ≡ inside ∷ inside ∷ inside ∷ inside ∷ inside ∷ []
root-mask = refl

-- The flattened tree is a CutTree over Fin 5 for the root mask.
flat-tree : C.CutTree (maskOf pts full)
flat-tree = flat
