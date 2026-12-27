{-# OPTIONS --safe --without-K #-}
-- Shapes and indices cut out of a leg list by subsets of legs.
--
-- A `Mask` (`Tensor.PartitionMask`) selects a set of legs of a tensor on `ds`.  For a mask N,
--   Sel ds N     the dimensions of the selected legs,
--   Unsel ds N   the dimensions of the other legs,
--   mergeT N a b the index of `ds` with selected part a and unselected part b.
-- The pair (Sel ds N, Unsel ds N) is the cut of a tensor with left side N (`Tensor.LegContractionRank`).
--
-- Deleting a set L of legs gives `Unsel ds L`.  Inside it, a cut N of the original tensor that does not meet L
-- becomes `keptMask N L`: the legs of N that survive.  `Disj N L` says N and L are disjoint.  The row shapes
-- `Sel (Unsel ds L) (keptMask N L)` and `Sel ds N` are equal only propositionally, so `rowsUp` converts
-- indices by recursion.  `Collapse ds L` replaces the legs of L by legs of dimension 1 and `dropIx` forgets
-- them again.  Independent of the coefficients.
module Tensor.MaskShape where

open import Data.Nat.Base using (ℕ)
open import Data.Bool.Base using (Bool; true; false)
open import Data.List.Base using (List; []; _∷_)
open import Data.Product.Base using (_×_; _,_)
open import Data.Unit.Base using (⊤; tt)
open import Data.Empty using (⊥)
open import Tensor.Index using (Shape; Index)
open import Tensor.PartitionMask using (Mask)

Sel Unsel : (ds : Shape) → Mask ds → Shape
Sel []       _            = []
Sel (d ∷ ds) (true  , N)  = d ∷ Sel ds N
Sel (d ∷ ds) (false , N)  = Sel ds N

Unsel []       _            = []
Unsel (d ∷ ds) (true  , N)  = Unsel ds N
Unsel (d ∷ ds) (false , N)  = d ∷ Unsel ds N

Collapse : (ds : Shape) → Mask ds → Shape
Collapse []       _            = []
Collapse (d ∷ ds) (true  , L)  = 1 ∷ Collapse ds L
Collapse (d ∷ ds) (false , L)  = d ∷ Collapse ds L

mergeT : ∀ {ds} (N : Mask ds) → Index (Sel ds N) → Index (Unsel ds N) → Index ds
mergeT {[]}     _            _        _        = tt
mergeT {d ∷ ds} (true  , N)  (i , a)  b        = i , mergeT N a b
mergeT {d ∷ ds} (false , N)  a        (j , b)  = j , mergeT N a b

-- The index of the surviving legs of a collapsed index.
dropIx : ∀ {ds} (L : Mask ds) → Index (Collapse ds L) → Index (Unsel ds L)
dropIx {[]}     _            _        = tt
dropIx {d ∷ ds} (true  , L)  (_ , is) = dropIx L is
dropIx {d ∷ ds} (false , L)  (i , is) = i , dropIx L is

-- The legs of N that are not deleted.
keptMask : ∀ {ds} (N L : Mask ds) → Mask (Unsel ds L)
keptMask {[]}     _            _            = tt
keptMask {d ∷ ds} (n , N)      (true  , L)  = keptMask N L
keptMask {d ∷ ds} (n , N)      (false , L)  = n , keptMask N L

-- N and L share no leg.
Disj : ∀ {ds} → Mask ds → Mask ds → Set
Disj {[]}     _            _            = ⊤
Disj {d ∷ ds} (true  , N)  (true  , L)  = ⊥
Disj {d ∷ ds} (true  , N)  (false , L)  = Disj N L
Disj {d ∷ ds} (false , N)  (_     , L)  = Disj N L

-- A selected index of the surviving legs is a selected index of all legs.
rowsUp : ∀ {ds} (N L : Mask ds) → Disj N L →
  Index (Sel (Unsel ds L) (keptMask N L)) → Index (Sel ds N)
rowsUp {[]}     _            _            _ _       = tt
rowsUp {d ∷ ds} (true  , N)  (true  , L)  ()
rowsUp {d ∷ ds} (true  , N)  (false , L)  δ (i , a) = i , rowsUp N L δ a
rowsUp {d ∷ ds} (false , N)  (true  , L)  δ a       = rowsUp N L δ a
rowsUp {d ∷ ds} (false , N)  (false , L)  δ a       = rowsUp N L δ a
