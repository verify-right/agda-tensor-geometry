{-# OPTIONS --safe --without-K #-}
-- A hull certificate is a nonempty list of sites, each a point obtained
-- from the same denominator-cleared convex combination of two fixed
-- endpoint vectors X and Y as in Arithmetic.SegmentExtrema. Every site's
-- dot-product projection therefore lies between dot c X and dot c Y
-- (SegmentExtrema.dot-between). This module extends that single-site
-- bound to the minimum and maximum projection of a whole certificate,
-- and shows that consing one more site onto a certificate updates both
-- extrema by combining the old extremum with the new projection, with
-- both bounds remaining in force on the extended certificate.
-- `bound-lo`, `bound-hi` and `dot-between` are reused, not reproved.
module Arithmetic.ProjectionHull where

open import Arithmetic.SegmentExtrema using (dot; dot-between)
open import Data.Fin.Base using (Fin)
open import Data.Integer.Base using (ℤ; +_; _+_; _*_; _≤_; _⊓_; _⊔_)
open import Data.Integer.Properties using (⊓-glb; ⊔-lub)
open import Data.List.Base using (List; []) renaming (_∷_ to _∷ₗ_)
open import Data.List.NonEmpty using (List⁺; _∷_; toList)
open import Data.Nat.Base using (ℕ) renaming (_+_ to _+ℕ_)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Relation.Nullary.Negation.Core using (¬_)

module _ {n : ℕ} (c X Y : Fin n → ℤ) where

  -- A site: a point Z obtained from X and Y by a denominator-cleared
  -- convex combination with nonnegative integer weights a, b and
  -- positive denominator d ≡ a + b, as in SegmentExtrema.bound-lo /
  -- bound-hi / dot-between.
  record Site : Set where
    constructor site
    field
      Z     : Fin n → ℤ
      a b d : ℕ
      d≡a+b : d ≡ a +ℕ b
      d≢0   : ¬ d ≡ 0
      combo : ∀ i → (+ d) * Z i ≡ (+ a) * X i + (+ b) * Y i

  open Site

  -- A site's projection, the dot product of c with its point.
  proj : Site → ℤ
  proj s = dot c (Z s)

  -- The single-site betweenness bound, reused from SegmentExtrema.
  between : ∀ s → (dot c X ⊓ dot c Y) ≤ proj s × proj s ≤ (dot c X ⊔ dot c Y)
  between s = dot-between {a = a s} {b = b s} {d = d s} (d≡a+b s) (d≢0 s) c X Y (Z s) (combo s)

  -- A hull certificate: a nonempty list of sites.
  Hull : Set
  Hull = List⁺ Site

  -- The minimum projection of a site together with the sites in a
  -- (possibly empty) list, an element of the nonempty s ∷ ss.
  minProjFrom : Site → List Site → ℤ
  minProjFrom s []         = proj s
  minProjFrom s (s' ∷ₗ ss) = proj s ⊓ minProjFrom s' ss

  -- The maximum projection of a site together with the sites in a
  -- (possibly empty) list, an element of the nonempty s ∷ ss.
  maxProjFrom : Site → List Site → ℤ
  maxProjFrom s []         = proj s
  maxProjFrom s (s' ∷ₗ ss) = proj s ⊔ maxProjFrom s' ss

  -- The minimum projection in the certificate, an element of the list.
  minProj : Hull → ℤ
  minProj (s ∷ ss) = minProjFrom s ss

  -- The maximum projection in the certificate, an element of the list.
  maxProj : Hull → ℤ
  maxProj (s ∷ ss) = maxProjFrom s ss

  -- The minimum projection of a site together with a list of further
  -- sites is at least the minimum of the two endpoint projections.
  lowerFrom : ∀ s ss → (dot c X ⊓ dot c Y) ≤ minProjFrom s ss
  lowerFrom s []         = proj₁ (between s)
  lowerFrom s (s' ∷ₗ ss) = ⊓-glb (proj₁ (between s)) (lowerFrom s' ss)

  -- The maximum projection of a site together with a list of further
  -- sites is at most the maximum of the two endpoint projections.
  upperFrom : ∀ s ss → maxProjFrom s ss ≤ (dot c X ⊔ dot c Y)
  upperFrom s []         = proj₂ (between s)
  upperFrom s (s' ∷ₗ ss) = ⊔-lub (proj₂ (between s)) (upperFrom s' ss)

  -- The minimum projection of a certificate is at least the minimum of
  -- the two endpoint projections.
  lower : ∀ h → (dot c X ⊓ dot c Y) ≤ minProj h
  lower (s ∷ ss) = lowerFrom s ss

  -- The maximum projection of a certificate is at most the maximum of
  -- the two endpoint projections.
  upper : ∀ h → maxProj h ≤ (dot c X ⊔ dot c Y)
  upper (s ∷ ss) = upperFrom s ss

  -- Consing one more site onto a certificate: the new minimum is the
  -- old minimum combined with the new site's projection by ⊓, the new
  -- maximum likewise by ⊔, and both betweenness bounds still hold on
  -- the extended certificate.
  add : ∀ s h →
    (minProj (s ∷ toList h) ≡ proj s ⊓ minProj h) ×
    (maxProj (s ∷ toList h) ≡ proj s ⊔ maxProj h) ×
    (dot c X ⊓ dot c Y) ≤ minProj (s ∷ toList h) ×
    maxProj (s ∷ toList h) ≤ (dot c X ⊔ dot c Y)
  add s h@(s' ∷ ss) = refl , refl , lower (s ∷ toList h) , upper (s ∷ toList h)
