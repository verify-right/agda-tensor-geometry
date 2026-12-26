{-# OPTIONS --safe --without-K #-}

-- Deduplication preserves the cyclic order of sectors. Each boundary
-- may acquire its own positive scale factor, including at the seam.
module Arithmetic.CroftonSectorAlignment where

open import Arithmetic.ConvexSplit using (scale)
open import Arithmetic.CroftonArcs using (neg-scale)
open import Arithmetic.CroftonComplete using (upRays-upper)
open import Arithmetic.CroftonDedupOrder using (dedupSites)
open import Arithmetic.CroftonRayCoverage using (dedup-directions)
open import Arithmetic.CroftonSectors using (adj; cyc; sectors)
open import Arithmetic.CroftonSorted using (SE)
open import Arithmetic.CroftonStrict using (par-scale⁺; se-zero)
open import Arithmetic.ProjectionChain using (Vec; Upper; neg)
open import Data.List.Base using ([]; _∷_; map; _++_)
open import Data.List.Relation.Binary.Pointwise using (Pointwise; []; _∷_; ++⁺)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.Product.Base using (_×_; _,_; ∃)
open import Data.Rational.Base using (0ℚ; _<_)
open import Relation.Binary.PropositionalEquality using (_≡_; trans; cong)

SameRay : Vec → Vec → Set
SameRay x y = ∃ λ c → 0ℚ < c × scale c x ≡ y

SameSector : Vec × Vec → Vec × Vec → Set
SameSector (a , b) (x , y) = SameRay a x × SameRay b y

private
  positive : ∀ {xs ys} → All Upper xs → All Upper ys →
    Pointwise SE xs ys → Pointwise SameRay xs ys
  positive [] [] [] = []
  positive {x ∷ xs} {y ∷ ys} (u ∷ us) (v ∷ vs) (s ∷ ss) =
    par-scale⁺ {x} {y} u v (se-zero {x} {y} s) ∷ positive us vs ss

  opposite : ∀ {xs ys} → Pointwise SameRay xs ys →
    Pointwise SameRay (map neg xs) (map neg ys)
  opposite [] = []
  opposite {x ∷ xs} ((c , p , e) ∷ ss) =
    (c , p , trans (neg-scale c x) (cong neg e)) ∷ opposite ss

  adjacent : ∀ {xs ys} → Pointwise SameRay xs ys →
    Pointwise SameSector (adj xs) (adj ys)
  adjacent [] = []
  adjacent (_ ∷ []) = []
  adjacent (a ∷ rest@(b ∷ _)) = (a , b) ∷ adjacent rest

  circle : ∀ {xs ys} → Pointwise SameRay xs ys →
    Pointwise SameSector (cyc xs) (cyc ys)
  circle [] = []
  circle rs@(r ∷ _) = adjacent (++⁺ rs (r ∷ []))

align-circles : ∀ {xs ys} → All Upper xs → All Upper ys → Pointwise SE xs ys →
  Pointwise SameSector (cyc (xs ++ map neg xs)) (cyc (ys ++ map neg ys))
align-circles ux uy rel = circle (++⁺ rs (opposite rs))
  where rs = positive ux uy rel

dedup-sectors : ∀ xs → Pointwise SameSector (sectors xs) (sectors (dedupSites xs))
dedup-sectors xs =
  align-circles (upRays-upper xs) (upRays-upper (dedupSites xs)) (dedup-directions xs)
