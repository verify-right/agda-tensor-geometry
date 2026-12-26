{-# OPTIONS --safe --without-K #-}
-- One-point submodularity `Pair` of the hull-polygon width wL for a length ℓ, modulo a
-- calibration certificate with rational directions: Arithmetic.EuclidPairDir at the
-- directions embedded in K² (`embedW`).
--
-- Let ℓ be a length over the ordered domain K (e.g. the Euclidean length over Rad,
-- Arithmetic.OrderedDomainLength.Lengths) and D a list of rational directions u with
-- weights c ≥ 0 in K. D is calibrated on an edge e if  cabK D e = Σ c·ι|⟨u,e⟩| = ℓ e
-- (Arithmetic.WeightedAbsLengthK). `EuclidCalibration C x y D` asks for this on the edges of
-- the hull polygons of C, x∷C, y∷C, x∷y∷C. Since ι|⟨u,e⟩| = |⟨ι u, ι e⟩| (`cab-embedW`),
-- such a D is a certificate in the sense of Arithmetic.EuclidPairDir, whose `euclid-pairD`
-- gives `euclid-pair`.
--
-- Nothing here constructs a certificate: it is a finite family of linear identities in K
-- (examples/python/euclid_direction_weights.py searches for one with exact arithmetic).
-- ℓ is any length; the module is not specific to the Euclidean norm.
open import Arithmetic.ConvexSplit using (Point)
open import Arithmetic.LengthHomogeneity using (Homogeneous)
open import Arithmetic.LengthLaws using (LengthLaws)
open import Arithmetic.OrderedDomain using (OrderedDomain; module Lemmas)
open import Arithmetic.OrderedDomainLength using (Embedding; module Lengths)
module Arithmetic.EuclidPair (K : OrderedDomain) (E : Embedding K)
  (L : LengthLaws (Lengths.group K E)) (H : Homogeneous (Lengths.group K E) L (Lengths.scaling K E))
  (ℓ : Point → OrderedDomain.Carrier K) (isℓ : ∀ e → LengthLaws.IsLen L e (ℓ e)) where

open import Arithmetic.ConvexSplit using (Point)
open import Arithmetic.DirectionalWidthK K E using (WeightsK; NonNegK; cabK)
open import Arithmetic.HullPolygon using (HullRep; hullPolygon)
open import Arithmetic.OrderedOperations using (standard; module Operations)
open import Arithmetic.ProjectionChain using (dot; edges)
open import Arithmetic.ProjectionChainEmbed K E using (embedVec; embedVec-dot)
open import Arithmetic.RadicalArchimedean using (module Over)
open import Arithmetic.ZonogonWidthDir K E using (WeightsD; NonNegD; cabD)
open import Data.List.Base using (List; []; _∷_)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.All as All using (All; []; _∷_)
open import Data.Product.Base using (_,_)
open import Data.Rational.Base using (0ℚ) renaming (∣_∣ to ∣_∣ℚ)
import Data.Rational.Properties as Q
open import Data.Sum.Base using (inj₁; inj₂)
open import Data.Unit.Base using (⊤; tt)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst)
import Arithmetic.EuclidPairDir K E L H ℓ isℓ as Dir
open Dir using (distribK) public
import Arithmetic.WListPrice (Lengths.group K E) L (Lengths.scaling K E) distribK H ℓ isℓ as WP

open OrderedDomain K
open Embedding E
open Over K E using (ι-neg)
open Operations (standard K) using (∣_∣; 0≤p⇒∣p∣≡p; p≤0⇒∣p∣≡-p)

-- D is calibrated on the edges of the hull polygon of A.
CalOn : WeightsK → List Point → Set
CalOn D [] = ⊤
CalOn D (x ∷ xs) = All (λ e → cabK D e ≡ ℓ e) (edges (HullRep.poly (hullPolygon x xs)))

-- Calibration for the four lists of one `Pair` instance.
record EuclidCalibration (C : List Point) (x y : Point) (D : WeightsK) : Set where
  field
    nonneg : NonNegK D
    cal-C : CalOn D C
    cal-xC : CalOn D (x ∷ C)
    cal-yC : CalOn D (y ∷ C)
    cal-xyC : CalOn D (x ∷ y ∷ C)

------------------------------------------------------------------------
-- Rational directions as directions in K²

embedW : WeightsK → WeightsD
embedW [] = []
embedW ((u , c) ∷ D) = (embedVec u , c) ∷ embedW D

embedW-nonneg : ∀ {D} → NonNegK D → NonNegD (embedW D)
embedW-nonneg [] = []
embedW-nonneg (0≤c ∷ nd) = 0≤c ∷ embedW-nonneg nd

ι-abs : ∀ q → ι ∣ q ∣ℚ ≡ ∣ ι q ∣
ι-abs q with Q.≤-total 0ℚ q
... | inj₁ 0≤q = trans (cong ι (Q.0≤p⇒∣p∣≡p 0≤q)) (sym (0≤p⇒∣p∣≡p (subst (_≤ ι q) ι-0 (ι-≤ 0≤q))))
... | inj₂ q≤0 = trans (cong ι (trans (sym (Q.∣-p∣≡∣p∣ q)) (Q.0≤p⇒∣p∣≡p (Q.neg-antimono-≤ q≤0))))
  (trans (ι-neg q) (sym (p≤0⇒∣p∣≡-p (subst (ι q ≤_) ι-0 (ι-≤ q≤0)))))

cab-embedW : ∀ D e → cabD (embedW D) e ≡ cabK D e
cab-embedW [] e = refl
cab-embedW ((u , c) ∷ D) e =
  cong₂ _+_ (cong (c *_) (sym (trans (ι-abs (dot u e)) (cong ∣_∣ (embedVec-dot u e))))) (cab-embedW D e)

CalOn-embedW : ∀ D A → CalOn D A → Dir.CalOn (embedW D) A
CalOn-embedW _ [] _ = tt
CalOn-embedW D (x ∷ xs) = All.map (λ {e} → trans (cab-embedW D e))

-- Pair for wL on one instance, from a calibration certificate with rational directions.
euclid-pair : ∀ {C x y D b} → EuclidCalibration C x y D → b ∈ C →
  (WP.wL (x ∷ y ∷ C) + WP.wL C) ≤ (WP.wL (x ∷ C) + WP.wL (y ∷ C))
euclid-pair {C} {x} {y} {D} c = Dir.euclid-pairD record
  { nonneg = embedW-nonneg nonneg
  ; cal-C = CalOn-embedW D C cal-C
  ; cal-xC = CalOn-embedW D (x ∷ C) cal-xC
  ; cal-yC = CalOn-embedW D (y ∷ C) cal-yC
  ; cal-xyC = CalOn-embedW D (x ∷ y ∷ C) cal-xyC
  }
  where open EuclidCalibration c
