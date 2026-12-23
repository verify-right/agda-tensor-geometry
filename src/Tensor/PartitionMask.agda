{-# OPTIONS --safe --without-K #-}
-- Subsets of the legs of a tensor and the indices they split into.
-- A `Mask` selects legs S; an index i splits into i|S (`inPart`) and i|S̄ (`outPart`).
-- Independent of the coefficients, so the types agree across coefficient rings.
module Tensor.PartitionMask where

open import Data.Bool.Base using (Bool; true; false)
open import Data.Fin.Base using (Fin)
open import Data.List.Base using ([]; _∷_)
open import Data.Product.Base using (_×_; _,_)
open import Data.Unit.Base using (⊤; tt)
open import Data.Empty using (⊥)
open import Tensor.Index using (Shape; Index)

-- A subset of legs, as one flag per leg.
Mask : Shape → Set
Mask []       = ⊤
Mask (d ∷ ds) = Bool × Mask ds

-- Indices of the selected legs and of the others.
In Out : (ds : Shape) → Mask ds → Set
In  []       _           = ⊤
In  (d ∷ ds) (true  , m) = Fin d × In ds m
In  (d ∷ ds) (false , m) = In ds m
Out []       _           = ⊤
Out (d ∷ ds) (true  , m) = Out ds m
Out (d ∷ ds) (false , m) = Fin d × Out ds m

inPart : ∀ {ds} (m : Mask ds) → Index ds → In ds m
inPart {[]}     _           _        = tt
inPart {d ∷ ds} (true  , m) (i , is) = i , inPart m is
inPart {d ∷ ds} (false , m) (i , is) = inPart m is

outPart : ∀ {ds} (m : Mask ds) → Index ds → Out ds m
outPart {[]}     _           _        = tt
outPart {d ∷ ds} (true  , m) (i , is) = outPart m is
outPart {d ∷ ds} (false , m) (i , is) = i , outPart m is

-- At least one leg is selected.
Some : (ds : Shape) → Mask ds → Set
Some []       _           = ⊥
Some (d ∷ ds) (true  , m) = ⊤
Some (d ∷ ds) (false , m) = Some ds m

