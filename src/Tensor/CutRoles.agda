{-# OPTIONS --safe --without-K #-}
-- Roles of the legs of a tensor relative to a cut, and the shapes they induce.
--
-- Each leg of a tensor on `ds` is a `row` leg (on the left of the cut), a `col` leg (on the right) or a `ctr`
-- leg (to be contracted away).  Deleting the `ctr` legs leaves the shape `Kept ds rs`, whose cut has the
-- same row legs and the `col` legs on the right.  Unlike `Tensor.PartitionMask`, which splits an index into
-- two parts, a role list classifies legs three ways, so one induction on the leg list covers both a subset
-- slice (`ctr` = the sliced legs) and a single-vector contraction (one `ctr` leg).
--
--   Rows ds rs   the dimensions of the `row` legs
--   Outs ds rs   the dimensions of the legs that are not `row` (`col` and `ctr`), i.e. the right side of the
--                cut of a tensor on `ds` whose left side is the `row` legs
--   Kept ds rs   `ds` without the `ctr` legs, with the roles `keptRoles ds rs` (no `ctr` left)
--   Collapse ds rs  `ds` with each `ctr` leg replaced by a leg of dimension 1 (the target shape of the
--                   restriction that performs the contraction)
--
-- `mergeT` reassembles an index of `ds` from its row part and its non-row part.  `rowsUp` turns a row index
-- of `Kept` into a row index of `ds`; the two row shapes are equal only propositionally, so the map is
-- defined by recursion.  Independent of the coefficients.
module Tensor.CutRoles where

open import Data.Nat.Base using (ℕ)
open import Data.List.Base using (List; []; _∷_)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (_×_; _,_)
open import Data.Unit.Base using (⊤; tt)
open import Tensor.Index using (Shape; Index)

data Role : Set where
  row col ctr : Role

Roles : Shape → Set
Roles []       = ⊤
Roles (d ∷ ds) = Role × Roles ds

Rows Outs Kept Collapse : (ds : Shape) → Roles ds → Shape
Rows []       _          = []
Rows (d ∷ ds) (row , rs) = d ∷ Rows ds rs
Rows (d ∷ ds) (col , rs) = Rows ds rs
Rows (d ∷ ds) (ctr , rs) = Rows ds rs

Outs []       _          = []
Outs (d ∷ ds) (row , rs) = Outs ds rs
Outs (d ∷ ds) (col , rs) = d ∷ Outs ds rs
Outs (d ∷ ds) (ctr , rs) = d ∷ Outs ds rs

Kept []       _          = []
Kept (d ∷ ds) (row , rs) = d ∷ Kept ds rs
Kept (d ∷ ds) (col , rs) = d ∷ Kept ds rs
Kept (d ∷ ds) (ctr , rs) = Kept ds rs

Collapse []       _          = []
Collapse (d ∷ ds) (row , rs) = d ∷ Collapse ds rs
Collapse (d ∷ ds) (col , rs) = d ∷ Collapse ds rs
Collapse (d ∷ ds) (ctr , rs) = 1 ∷ Collapse ds rs

-- Index of `Kept` read off an index of `Collapse` (forget the dimension-1 legs).
dropIx : ∀ {ds} (rs : Roles ds) → Index (Collapse ds rs) → Index (Kept ds rs)
dropIx {[]}     _          _        = tt
dropIx {d ∷ ds} (row , rs) (i , is) = i , dropIx rs is
dropIx {d ∷ ds} (col , rs) (i , is) = i , dropIx rs is
dropIx {d ∷ ds} (ctr , rs) (_ , is) = dropIx rs is

-- Roles of the surviving legs.
keptRoles : (ds : Shape) (rs : Roles ds) → Roles (Kept ds rs)
keptRoles []       _          = tt
keptRoles (d ∷ ds) (row , rs) = row , keptRoles ds rs
keptRoles (d ∷ ds) (col , rs) = col , keptRoles ds rs
keptRoles (d ∷ ds) (ctr , rs) = keptRoles ds rs

-- Reassemble an index of `ds` from its row part and its non-row part.
mergeT : ∀ {ds} (rs : Roles ds) → Index (Rows ds rs) → Index (Outs ds rs) → Index ds
mergeT {[]}     _          _        _        = tt
mergeT {d ∷ ds} (row , rs) (i , a)  b        = i , mergeT rs a b
mergeT {d ∷ ds} (col , rs) a        (j , b)  = j , mergeT rs a b
mergeT {d ∷ ds} (ctr , rs) a        (j , b)  = j , mergeT rs a b

-- A row index of the surviving legs is a row index of all legs.
rowsUp : ∀ {ds} (rs : Roles ds) → Index (Rows (Kept ds rs) (keptRoles ds rs)) → Index (Rows ds rs)
rowsUp {[]}     _          _       = tt
rowsUp {d ∷ ds} (row , rs) (i , a) = i , rowsUp rs a
rowsUp {d ∷ ds} (col , rs) a       = rowsUp rs a
rowsUp {d ∷ ds} (ctr , rs) a       = rowsUp rs a
