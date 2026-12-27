{-# OPTIONS --safe --without-K #-}
-- The mask `pairF fs i j` of the two legs at the positions i and j, and its behaviour under deletion of legs.
--
-- It is defined by recursion on the list of legs and on the two positions, so no position arithmetic is needed.
-- For i ≠ j the array `EprM (pairF fs i j) m` is the EPR pair of size m between the legs i and j (`Tensor.EPRPairMask`).
--   * `liftMask-pairF`  liftMask L (pairF (Unsel fs L) i j) ≡ pairF fs (liftPos L i) (liftPos L j):
--     with `Tensor.EPRMask.embed-restricts` an EPR witness for a tensor with deleted legs becomes one for the tensor itself.
open import Algebra.Bundles using (CommutativeSemiring)
module Tensor.EPRPairF {c ℓ} (R : CommutativeSemiring c ℓ) where

open import Data.Bool.Base using (true; false)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.List.Base using (List; []; _∷_; length)
open import Data.Product.Base using (_,_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong; cong₂)
open import Tensor.PartitionMask using (Mask)
open import Tensor.MaskShape
open import Tensor.EPRMask R using (liftMask)
open import Arithmetic.PositionProducts using (liftPos)

pairF : ∀ fs → Fin (length fs) → Fin (length fs) → Mask fs
pairF []       ()      _
pairF (d ∷ fs) zero    zero    = true  , noMask fs
pairF (d ∷ fs) zero    (suc j) = true  , unitMask fs j
pairF (d ∷ fs) (suc i) zero    = true  , unitMask fs i
pairF (d ∷ fs) (suc i) (suc j) = false , pairF fs i j

liftMask-no : ∀ {fs} (L : Mask fs) → liftMask L (noMask (Unsel fs L)) ≡ noMask fs
liftMask-no {[]}     _            = refl
liftMask-no {d ∷ fs} (true  , L)  = cong (false ,_) (liftMask-no L)
liftMask-no {d ∷ fs} (false , L)  = cong (false ,_) (liftMask-no L)

liftMask-unit : ∀ {fs} (L : Mask fs) (p : Fin (length (Unsel fs L))) →
  liftMask L (unitMask (Unsel fs L) p) ≡ unitMask fs (liftPos L p)
liftMask-unit {[]}     _            ()
liftMask-unit {d ∷ fs} (true  , L)  p       = cong (false ,_) (liftMask-unit L p)
liftMask-unit {d ∷ fs} (false , L)  zero    = cong (true ,_) (liftMask-no L)
liftMask-unit {d ∷ fs} (false , L)  (suc p) = cong (false ,_) (liftMask-unit L p)

liftMask-pairF : ∀ {fs} (L : Mask fs) (i j : Fin (length (Unsel fs L))) →
  liftMask L (pairF (Unsel fs L) i j) ≡ pairF fs (liftPos L i) (liftPos L j)
liftMask-pairF {[]}     _            ()
liftMask-pairF {d ∷ fs} (true  , L)  i       j       = cong (false ,_) (liftMask-pairF L i j)
liftMask-pairF {d ∷ fs} (false , L)  zero    zero    = cong (true ,_) (liftMask-no L)
liftMask-pairF {d ∷ fs} (false , L)  zero    (suc j) = cong (true ,_) (liftMask-unit L j)
liftMask-pairF {d ∷ fs} (false , L)  (suc i) zero    = cong (true ,_) (liftMask-unit L i)
liftMask-pairF {d ∷ fs} (false , L)  (suc i) (suc j) = cong (false ,_) (liftMask-pairF L i j)
