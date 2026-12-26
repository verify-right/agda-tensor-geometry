{-# OPTIONS --safe --without-K #-}

-- For nested site sets, take coarse boundary representatives directly
-- from the finer grid. This gives literal subdivision on one side and
-- positive rescaling on the other.
module Arithmetic.CroftonSiteRefinement where

open import Arithmetic.CroftonComplete using (upRays-upper)
open import Arithmetic.CroftonGridSubdivision using (closed; subdivide-circle)
open import Arithmetic.CroftonRaySelection using (Select; done; next; Selection; select-sites)
open import Arithmetic.CroftonRefineRays using (Subdivides)
open import Arithmetic.CroftonSectorAlignment using (SameSector; align-circles)
open import Arithmetic.CroftonSectors using (adj; cyc; sectors; upRays)
open import Arithmetic.CroftonSorted using (SE)
open import Arithmetic.CroftonStrict using (upRays-strict; upRays-two)
open import Arithmetic.ProjectionChain using (Vec; Upper; neg)
open import Arithmetic.UpperGeometry using (Strict)
open import Data.Empty using (⊥)
open import Data.List.Base using (List; []; _∷_; _++_; map)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Binary.Pointwise using (Pointwise; []; _∷_)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.List.Relation.Unary.All.Properties using (++⁻ʳ)
open import Data.List.Relation.Unary.AllPairs using (AllPairs)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Product.Base using (_×_; _,_; ∃₂)
import Data.Rational.Properties as Q
open import Arithmetic.CroftonComplete using (cross-self)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym)

Refinement : List Vec → List Vec → Set
Refinement xs ys = ∃₂ λ coarse fine →
  Pointwise SameSector (sectors xs) (adj coarse) × Subdivides coarse fine × adj fine ≡ sectors ys

private
  selected : ∀ {xs ys} → Select xs ys → All Upper ys → All Upper xs
  selected done _ = []
  selected (next {x} {_} {ys} cs sel) all with ++⁻ʳ cs {ys = x ∷ ys} all
  ... | u ∷ us = u ∷ selected sel us

  Two : List Vec → Set
  Two xs = ∃₂ λ x y → x ∈ xs × y ∈ xs × Strict x y

  more : ∀ {xs f us} → Two xs → Pointwise SE xs (f ∷ us) → us ≡ [] → ⊥
  more (x , _ , here refl , here refl , lt) (_ ∷ []) refl = Q.<-irrefl (sym (cross-self x)) lt
  more (_ , _ , here refl , there () , _) (_ ∷ []) refl
  more (_ , _ , there () , _) (_ ∷ []) refl

  assemble : ∀ xs ys → All Upper xs → All Upper ys → AllPairs Strict ys →
    Two xs → Selection xs ys → ∃₂ λ coarse fine →
    Pointwise SameSector (cyc (xs ++ map neg xs)) (adj coarse) ×
    Subdivides coarse fine × adj fine ≡ cyc (ys ++ map neg ys)
  assemble xs .(f ∷ fs) ux (u ∷ uy) sy two (f , fs , us , refl , sel , pw) =
    closed f us , closed f fs , align-circles ux (u ∷ selected sel uy) pw ,
    subdivide-circle f sel (more two pw) sy , refl

site-refinement : ∀ xs ys → (∀ {x} → x ∈ xs → x ∈ ys) → Refinement xs ys
site-refinement xs ys inc =
  assemble (upRays xs) (upRays ys) (upRays-upper xs) (upRays-upper ys)
    (upRays-strict ys) (upRays-two xs) (select-sites xs ys inc)
