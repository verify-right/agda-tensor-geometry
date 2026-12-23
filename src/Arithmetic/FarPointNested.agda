{-# OPTIONS --safe --without-K #-}
-- Eto A.6(d): the half perimeter of a polygon inside the hexagon.
--
-- Eto, The Integers We Thought We Knew, Lemma A.6(d):
-- https://hexagonmath.org/pdf/2612.04265v1#page=44
--
-- Let P be a polygon, not all of whose vertices are collinear, with vertices in
-- S ∪ {c − (t,0), c + (t,0)} where S lies in the square of radius ρ about c.
-- Those points lie in the hull of the hexagon (Arithmetic.FarPointHexagon.far-in-hull),
-- so Arithmetic.ClipChain.per-mono gives Per P ≤ Per hexagon = H + H
-- (Arithmetic.FarPointHexagonPer). Halving in K gives
--
--   W ≤ H,    W = ι(½) · Per P,   H = ι(2ρ) + a + a.
--
-- Theorem `half-per-bound`. Theorem `nested-excess` combines this with
-- Arithmetic.FarPointBound.far-point-excess: W − Δ ≤ ι b for u·b = ρ² whenever
-- the price Δ of the site set is at least the wire price T = ι(2t).
-- No hypothesis W ≤ H is left: it is a consequence of the polygon P.
module Arithmetic.FarPointNested where

open import Arithmetic.ClipChain using (per-mono)
open import Arithmetic.ClipPerimeter using (Has)
open import Arithmetic.ClipStep using (Hull)
open import Arithmetic.ConvexSplit using (Point)
open import Arithmetic.FarPointBound using (far-point-excess)
open import Arithmetic.FarPointHexagon using (hexagon; far-in-hull; SW; L; R)
open import Arithmetic.FarPointHexagonPer using (hexagon-per)
open import Arithmetic.OrderedDomain using (OrderedDomain; module Lemmas)
open import Arithmetic.OrderedDomainLength using (Embedding; module Lengths)
open import Arithmetic.PlanarEdgeSeparation using (NonCollinear)
open import Arithmetic.PolygonPerimeter using (Per; per-unique)
open import Arithmetic.ProjectionChain using (Vec; Polygon; edges; vertices)
open import Data.List.Base using (List; []; _∷_; _++_)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.All using (All)
open import Data.Product.Base using (∃; _×_; _,_; proj₁; proj₂)
open import Data.Rational.Base using () renaming (_≤_ to _≤ℚ_)
open import Data.Rational.Base as ℚ using (ℚ; 0ℚ; 1ℚ; ½) renaming (_+_ to _+ℚ_; _-_ to _-ℚ_; _*_ to _*ℚ_; _≤_ to _≤ℚ_; _<_ to _<ℚ_)
import Data.Rational.Properties as Q
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; subst)

module _ (K : OrderedDomain) (E : Embedding K) where
  open OrderedDomain K using (Carrier; _≤_; 0#; 1#) renaming (_+_ to _⊕_; _*_ to _⊗_; -_ to ⊖_)
  open Lemmas K hiding (_<_)
  open Embedding E
  open Lengths K E using (IsLenK; group; lengths)

  -- Half of x in K.
  half : Carrier → Carrier
  half x = ι ½ ⊗ x

  private
    ½+½ : ι ½ ⊕ ι ½ ≡ 1#
    ½+½ = trans (sym (ι-+ ½ ½)) ι-1

    half-double : ∀ x → half (x ⊕ x) ≡ x
    half-double x = trans (lem (ι ½) x) (trans (cong (_⊗ x) ½+½) (trans (*-comm 1# x) (*-identityˡ′ x)))
      where
      open S using (solve; _:+_; _:*_; :-_; _:=_; con)
      lem : ∀ h x → h ⊗ (x ⊕ x) ≡ (h ⊕ h) ⊗ x
      lem = solve 2 (λ h x → h :* (x :+ x) := (h :+ h) :* x) refl
      *-identityˡ′ : ∀ x → x ⊗ 1# ≡ x
      *-identityˡ′ = solve 1 (λ x → x :* con (Data.Integer.Base.+ 1) := x) refl
        where import Data.Integer.Base

    half-mono : ∀ {x y} → x ≤ y → half x ≤ half y
    half-mono {x} {y} h = ≤-trans (≤-reflexive (*-comm (ι ½) x))
      (≤-trans (*-monoʳ-≤-nonneg {x} {y} (ι ½) (≤-trans (≤-reflexive (sym ι-0)) (ι-≤ (Q.nonNegative⁻¹ ½))) h)
        (≤-reflexive (*-comm y (ι ½))))

  -- Generic part: Q is any polygon whose perimeter is H + H.
  module Generic (Q : Polygon) (q : Vec) (H : Carrier)
    (hQ : ∀ {pQ} → Per group lengths (edges Q) pQ → pQ ≡ H ⊕ H)
    (P : Polygon) (p : Vec) (nc : NonCollinear (vertices p (edges P)))
    (incl : ∀ {z} → z ∈ vertices p (edges P) → Hull Q q z) where

    pm : ∃ λ N → ∀ (K′ : OrderedDomain) (E′ : Embedding K′) →
      All (Has (Lengths.group K′ E′) (Lengths.lengths K′ E′)) N →
      ∃ λ pP → ∃ λ pQ → Per (Lengths.group K′ E′) (Lengths.lengths K′ E′) (edges P) pP ×
        Per (Lengths.group K′ E′) (Lengths.lengths K′ E′) (edges Q) pQ ×
        OrderedDomain._≤_ K′ pP pQ
    pm = per-mono P p Q q nc incl

    needed : List Point
    needed = proj₁ pm

    finish : ∀ {pP pQ} → Per group lengths (edges P) pP → Per group lengths (edges Q) pQ → pP ≤ pQ →
      ∃ λ pP′ → Per group lengths (edges P) pP′ × half pP′ ≤ H
    finish {pP} {pQ} PP PQ le = pP , PP ,
      ≤-trans (half-mono le) (≤-reflexive (trans (cong half (hQ PQ)) (half-double H)))

    -- Theorem. ½ · Per P ≤ H.
    half-per-bound : All (Has group lengths) needed → ∃ λ pP → Per group lengths (edges P) pP × half pP ≤ H
    half-per-bound hs = go (proj₂ pm K E hs)
      where
      go : (∃ λ pP → ∃ λ pQ → Per group lengths (edges P) pP × Per group lengths (edges Q) pQ × pP ≤ pQ) →
        ∃ λ pP → Per group lengths (edges P) pP × half pP ≤ H
      go (_ , _ , PP , PQ , le) = finish PP PQ le

  module _ (cx cy ρ t : ℚ) (0<ρ : 0ℚ <ℚ ρ) (ρ<t : ρ <ℚ t) {a : Carrier} (la : IsLenK (t -ℚ ρ , ρ) a)
    (P : Polygon) (p : Vec) (S : List Vec)
    (inbox : ∀ {x y} → (x , y) ∈ S → (cx -ℚ ρ ≤ℚ x × x ≤ℚ cx +ℚ ρ) × (cy -ℚ ρ ≤ℚ y × y ≤ℚ cy +ℚ ρ))
    (vs : ∀ {z} → z ∈ vertices p (edges P) → z ∈ S ++ L cx cy ρ t 0<ρ ρ<t ∷ R cx cy ρ t 0<ρ ρ<t ∷ [])
    (nc : NonCollinear (vertices p (edges P))) where

    private
      H : Carrier
      H = ι (ρ +ℚ ρ) ⊕ (a ⊕ a)

      hQ : ∀ {pQ} → Per group lengths (edges (hexagon ρ t 0<ρ ρ<t)) pQ → pQ ≡ H ⊕ H
      hQ PQ = per-unique group lengths PQ (hexagon-per K E ρ t 0<ρ ρ<t la)

      incl : ∀ {z} → z ∈ vertices p (edges P) → Hull (hexagon ρ t 0<ρ ρ<t) (SW cx cy ρ t 0<ρ ρ<t) z
      incl m = far-in-hull cx cy ρ t 0<ρ ρ<t S inbox (vs m)

      module G = Generic (hexagon ρ t 0<ρ ρ<t) (SW cx cy ρ t 0<ρ ρ<t) H hQ P p nc incl

    -- Theorem. ½ · Per P ≤ H = ι(2ρ) + a + a.
    half-per-bound : All (Has group lengths) G.needed → ∃ λ pP → Per group lengths (edges P) pP × half pP ≤ H
    half-per-bound = G.half-per-bound

    -- Theorem. The far-point excess bound for the half perimeter of P.
    nested-excess : ∀ (b : ℚ) {Δ T} → (t -ℚ ρ) *ℚ b ≡ ρ *ℚ ρ → T ≡ ι (t +ℚ t) → T ≤ Δ →
      All (Has group lengths) G.needed →
      ∃ λ pP → Per group lengths (edges P) pP × half pP ⊕ ⊖ Δ ≤ ι b
    nested-excess b {Δ} {T} ub wire grows hs = finish (half-per-bound hs)
      where
      finish : (∃ λ pP → Per group lengths (edges P) pP × half pP ≤ H) →
        ∃ λ pP → Per group lengths (edges P) pP × half pP ⊕ ⊖ Δ ≤ ι b
      finish (pP , PP , le) = pP , PP ,
        far-point-excess K E ρ t b {a} {half pP} {Δ} {T} 0<ρ ρ<t ub la le wire grows
