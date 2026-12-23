{-# OPTIONS --safe --without-K #-}
-- The A.10 limit in the carrier Rad.
--
-- Arithmetic.A10Limit.Limit takes a carrier M with `HasRoots` and
-- `NoInfinitesimals`. Arithmetic.RadicalUnionRoots provides both for
-- M = Rad (Arithmetic.RadicalUnion), and total Euclidean lengths. The
-- perimeters Per of any list of edges, and hence `Measured Rad _ R` for every
-- rational hull R, then exist without hypotheses (`measured-rad`); the
-- half perimeter is ι(1/2) times the perimeter.
--
-- `a10-limit-rad` applies `a10-limit′` with M := Rad. Hypotheses that
-- remain (the geometric and tower-level data of A10Limit.Limit.Hyp′):
--   price, mono, wire    a price in Rad, monotone, with the wire law
--   measK                perimeters of the hulls RS and RB ε in the finite
--                        tower Kε (Arithmetic.A10Finite)
--   compare′             ExcessCompare in Rad
module Arithmetic.A10Union where

open import Arithmetic.A10Finite using (RatHull; Measured; InSquare; far-set; poly)
open import Arithmetic.A10Limit using (module Limit)
open import Arithmetic.A10Trace using (farT⁺; farT⁺->)
open import Arithmetic.FarPointHexagon using (L; R)
open import Algebra.Structures using (IsCommutativeRing)
open import Arithmetic.NoInfinitesimals using (half; half+half)
open import Arithmetic.OrderedDomain using (OrderedDomain; module Lemmas)
open import Arithmetic.OrderedDomainLength using (Embedding; module Lengths)
import Arithmetic.PolygonPerimeter as PP
open import Arithmetic.ProjectionChain using (Polygon; Vec; vertices; edges)
open import Arithmetic.RadicalUnion using (Rad; Rad-embedding)
open import Arithmetic.RadicalUnionRoots using (rad-hasRoots; rad-noinf; rad-total-length)
open import Data.List.Base using (List; []; _∷_; map)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.Product.Base using (Σ; _,_; proj₁; proj₂)
open import Data.Rational.Base as ℚ using (ℚ; 0ℚ; 1ℚ) renaming (_+_ to _+ℚ_; _<_ to _<ℚ_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂)

private module RadD = OrderedDomain Rad
private module RadL = Lemmas Rad
private module Len = Lengths Rad Rad-embedding
open Embedding Rad-embedding using (ι; ι-+; ι-*; ι-1)

-- A perimeter of every list of edges in Rad.
per-total : ∀ es → Σ RadD.Carrier (PP.Per Len.group Len.lengths es)
per-total [] = RadD.0# , PP.nil
per-total (e ∷ es) = proj₁ (rad-total-length e) RadD.+ proj₁ (per-total es)
  , PP.cons (proj₂ (rad-total-length e)) (proj₂ (per-total es))

-- The half perimeter: ι(1/2) · perimeter.
measured-rad : ∀ {Z} (R : RatHull Z) → Measured Rad Rad-embedding R
measured-rad R = record
  { pp = p ; W = ι (half 1ℚ) RadD.* p ; per = proj₂ (per-total (edges (poly R)))
  ; half = trans (sym (IsCommutativeRing.distribʳ RadD.isCommutativeRing p (ι (half 1ℚ)) (ι (half 1ℚ))))
      (trans (cong (λ z → z RadD.* p) (trans (sym (ι-+ (half 1ℚ) (half 1ℚ))) (trans (cong ι (half+half 1ℚ)) ι-1)))
        (IsCommutativeRing.*-identityˡ RadD.isCommutativeRing p)) }
  where p = proj₁ (per-total (edges (poly R)))

module A10Rad (cx cy ρ : ℚ) (0<ρ : 0ℚ <ℚ ρ) (S : List Vec) (inbox : InSquare cx cy ρ S)
  (RS : RatHull S) (RB : ∀ ε (0<ε : 0ℚ <ℚ ε) → RatHull (far-set cx cy ρ 0<ρ S ε 0<ε)) where

  module Lim = Limit Rad Rad-embedding rad-noinf rad-hasRoots cx cy ρ 0<ρ S inbox RS RB

  -- W_S ≤ price S in Rad, given a monotone price with the wire law, the
  -- perimeters of the hulls in each finite tower Kε, and ExcessCompare.
  module Hyp
    (price : List Vec → RadD.Carrier)
    (mono : ∀ {Z Z′} → (∀ {z} → z ∈ Z → z ∈ Z′) → price Z RadD.≤ price Z′)
    (wire : ∀ ε (0<ε : 0ℚ <ℚ ε) → price (L cx cy ρ (farT⁺ ρ ε 0<ε) 0<ρ (farT⁺-> ρ ε 0<ε 0<ρ)
              ∷ R cx cy ρ (farT⁺ ρ ε 0<ε) 0<ρ (farT⁺-> ρ ε 0<ε 0<ρ) ∷ []) ≡ ι (farT⁺ ρ ε 0<ε +ℚ farT⁺ ρ ε 0<ε))
    (measK : ∀ ε (0<ε : 0ℚ <ℚ ε) → Measured (Lim.Kε ε 0<ε) (Lim.Eε ε 0<ε) (RB ε 0<ε))
    (compare′ : ∀ ε (0<ε : 0ℚ <ℚ ε) →
      Measured.W (measured-rad RS) RadD.+ price (far-set cx cy ρ 0<ρ S ε 0<ε)
        RadD.≤ Measured.W (measured-rad (RB ε 0<ε)) RadD.+ price S) where

    a10-limit-rad : Measured.W (measured-rad RS) RadD.≤ price S
    a10-limit-rad = Lim.Hyp′.a10-limit′ price mono wire measK (λ ε 0<ε → measured-rad (RB ε 0<ε)) (measured-rad RS) compare′
