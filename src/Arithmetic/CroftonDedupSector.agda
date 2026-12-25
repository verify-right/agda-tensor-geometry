{-# OPTIONS --safe --without-K #-}
-- Coincident sites give the same cut terms on every original sector
-- when the rank depends only on the set of prefix positions.
module Arithmetic.CroftonDedupSector where

open import Arithmetic.CroftonArcs using (sectors-strict)
open import Arithmetic.CroftonCyclicSum using (dot-⊟)
open import Arithmetic.CroftonDedupCuts using (SetDet)
import Arithmetic.CroftonDedupCuts as Cuts
open import Arithmetic.CroftonDedupOrder using (Inj; dedupSites)
open import Arithmetic.CroftonRefine using (SiteCompat)
open import Arithmetic.CroftonSectors using (_⊞_; _⊟_; sectors; tie⇒equal)
open import Arithmetic.CroftonSiteCompat using (sectors-siteCompat)
open import Arithmetic.CroftonStrict using (SP)
import Arithmetic.CroftonTwoSitePrice as TS
open import Arithmetic.OrderedDomain using (OrderedDomain)
open import Arithmetic.OrderedDomainLength using (Embedding; module Lengths)
open import Arithmetic.ProjectionChain using (dot)
open import Data.List.Membership.Propositional using (_∈_)
import Data.List.Relation.Unary.All as All
open import Data.Product.Base using (Σ; _,_)
open import Data.Rational.Base using (_-_)
import Data.Rational.Properties as Q
open import Relation.Binary.PropositionalEquality using (sym; trans; cong)

-- An equal projection forces the difference to be orthogonal to both
-- boundary rays. Their positive cross product forces that difference to vanish.
interior-inj : ∀ {sites A B} → SiteCompat sites (A , B) → SP (A , B) →
  Inj (A ⊞ B) sites
interior-inj {sites} {A} {B} cp sp {x} {y} mx my eq =
  TS.⊟-zero x y (tie⇒equal {A} {B} {x ⊟ y} (cp x y mx my)
    (λ h → Q.<⇒≢ sp (sym h))
    (trans (dot-⊟ m x y) (trans (cong (_- dot m y) eq) (Q.+-inverseʳ (dot m y)))))
  where m = A ⊞ B

sector-inj : ∀ sites {A B} → (A , B) ∈ sectors sites → Inj (A ⊞ B) sites
sector-inj sites {A} {B} mem =
  interior-inj {sites} {A} {B} (sectors-siteCompat sites mem) (All.lookup (sectors-strict sites) mem)

module WithTotal (K : OrderedDomain) (E : Embedding K)
  (tl : ∀ v → Σ (OrderedDomain.Carrier K) (Lengths.IsLenK K E v)) where
  open TS.WithTotal K E tl using (sectorTerms)
  open Cuts.WithTotal K E tl using (sector-dedup)

  original-sector-dedup : ∀ rk → SetDet rk → ∀ sites {A B} → (A , B) ∈ sectors sites →
    TS._≋_ K E (sectorTerms rk sites (A , B)) (sectorTerms rk (dedupSites sites) (A , B))
  original-sector-dedup rk sd sites {A} {B} mem =
    sector-dedup rk sd A B sites (sector-inj sites mem)
