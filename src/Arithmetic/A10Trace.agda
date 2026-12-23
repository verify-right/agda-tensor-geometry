{-# OPTIONS --safe --without-K #-}
-- The ε-form of the A.10 bound and its limit step, in one radical tower.
--
-- Eto, The Integers We Thought We Knew, Lemma A.10 (far-point squeeze):
-- https://hexagonmath.org/pdf/2612.04265v1#page=45
--
-- Setting. S is a finite set of rational points in the square of half-side
-- ρ > 0 about c. For a rational ε > 0 put
--
--     t = ρ + ρ²/ε,        u = t − ρ,        u·ε = ρ²,
--
-- the far points L, R = c ∓ (t,0), and S' = S ∪ {L, R}. The hexagon of
-- Arithmetic.FarPointHexagon has the vertices of the square and L, R and
-- contains S'.
--
-- Hypotheses (named, not proved here).
--   PerMono K E   perimeter monotonicity: if the vertices of a non-collinear
--                 polygon P lie in the convex hull of the vertices of Q, then
--                 Per P ≤ Per Q.
--   Augmented     the hypotheses of Arithmetic.FarPointBound at t: a length a
--                 of (u, ρ) in K, a hull polygon of S' with half perimeter W,
--                 the wire law T = ι(2t), T ≤ Δ, and the comparison Δ ≤ Δ_S
--                 of the price of S' with the price of S.
--   NoInfinitesimals G ι for the limit step (holds in every radical tower).
--
-- Results.
--   W-mono        S ⊆ S' gives W_S ≤ W_S' from PerMono.
--   excess-ε      W' − Δ ≤ ι ε  (FarPointBound with b = ε).
--   a10-ε         W_S ≤ Δ_S + ι ε.
--   limit         (∀ ε > 0, a ≤ b + ι ε) ⇒ a ≤ b, from NoInfinitesimals.
--   a10           W_S ≤ Δ_S, given Augmented for every rational ε > 0.
--
-- The comparison Δ ≤ Δ_S is the part of A.10 that comes from the cutting
-- trace (Arithmetic.CutStep); it is a field of Augmented, not derived.
module Arithmetic.A10Trace where

open import Arithmetic.ConvexCalculus using (module Calc)
open import Arithmetic.FarPointBound as FPB using ()
open import Arithmetic.FarPointHexagon using (hexagon; SW; far-in-hull; L; R)
open import Arithmetic.FarPointHexagonPer using (hexagon-per)
open import Arithmetic.NoInfinitesimals using (NoInfinitesimals)
open import Arithmetic.NoInfinitesimalsTower using (radical-noinf)
open import Arithmetic.RadicalTowerOrder using (Good; tower; Level)
open import Arithmetic.OrderedDomain using (OrderedDomain; module Lemmas)
open import Arithmetic.OrderedDomainLength using (Embedding; module Lengths)
open import Arithmetic.PlanarEdgeSeparation using (NonCollinear)
open import Arithmetic.PolygonPerimeter using (Per)
open import Arithmetic.ProjectionChain using (Polygon; Vec; vertices; edges)
open import Arithmetic.WalkTelescope using (QPlane)
open import Arithmetic.Zonogon using (∈L)
open import Data.Empty using (⊥-elim)
open import Data.List.Base using (List; _∷_; _++_; [])
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Membership.Propositional.Properties using (∈-++⁺ˡ)
open import Data.Product.Base using (_,_; _×_)
open import Data.Rational.Base as ℚ using (ℚ; 0ℚ; 1/_; NonZero; Positive)
  renaming (_+_ to _+ℚ_; _-_ to _-ℚ_; _*_ to _*ℚ_; _<_ to _<ℚ_; _≤_ to _≤ℚ_)
import Data.Rational.Properties as Q
open import Data.Rational.Tactic.RingSolver using (solve-∀)
open import Relation.Binary.Definitions using (tri<; tri≈; tri>)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; subst; subst₂)
open Calc QPlane using (Conv)

------------------------------------------------------------------------
-- The cut position t = ρ + ρ²/ε

farT : (ρ ε : ℚ) → {{_ : NonZero ε}} → ℚ
farT ρ ε = ρ +ℚ (ρ *ℚ ρ) *ℚ (1/ ε)

-- (t − ρ)·ε = ρ².
farT-gap : ∀ ρ ε {{_ : NonZero ε}} → (farT ρ ε -ℚ ρ) *ℚ ε ≡ ρ *ℚ ρ
farT-gap ρ ε = trans (lem ρ ε (1/ ε))
  (trans (cong (ρ *ℚ ρ *ℚ_) (Q.*-inverseˡ ε)) (Q.*-identityʳ (ρ *ℚ ρ)))
  where lem : ∀ ρ ε x → (ρ +ℚ (ρ *ℚ ρ) *ℚ x -ℚ ρ) *ℚ ε ≡ (ρ *ℚ ρ) *ℚ (x *ℚ ε)
        lem = solve-∀

-- ρ < t.
farT-> : ∀ ρ ε {{_ : NonZero ε}} → 0ℚ <ℚ ρ → 0ℚ <ℚ ε → ρ <ℚ farT ρ ε
farT-> ρ ε 0<ρ 0<ε = subst₂ _<ℚ_ (Q.+-identityˡ ρ) (back ρ (farT ρ ε)) (Q.+-monoˡ-< ρ 0<u)
  where
  u = farT ρ ε -ℚ ρ
  back : ∀ ρ t → (t -ℚ ρ) +ℚ ρ ≡ t
  back = lem where
    lem : ∀ ρ t → (t -ℚ ρ) +ℚ ρ ≡ t
    lem = solve-∀
  0<ρρ : 0ℚ <ℚ ρ *ℚ ρ
  0<ρρ = subst (_<ℚ ρ *ℚ ρ) (Q.*-zeroʳ ρ) (Q.*-monoʳ-<-pos ρ {{ℚ.positive 0<ρ}} 0<ρ)
  0<u : 0ℚ <ℚ u
  0<u = Q.*-cancelʳ-<-nonNeg ε {{ℚ.nonNegative (Q.<⇒≤ 0<ε)}}
    (subst₂ _<ℚ_ (sym (Q.*-zeroˡ ε)) (sym (farT-gap ρ ε)) 0<ρρ)

-- The same with a proof of 0 < ε in place of an instance.
nonZero⁺ : ∀ {ε} → 0ℚ <ℚ ε → NonZero ε
nonZero⁺ {ε} 0<ε = ℚ.≢-nonZero (λ e → Q.<-irrefl (sym e) 0<ε)

farT⁺ : ∀ ρ ε → 0ℚ <ℚ ε → ℚ
farT⁺ ρ ε 0<ε = farT ρ ε {{nonZero⁺ 0<ε}}

farT⁺-gap : ∀ ρ ε (0<ε : 0ℚ <ℚ ε) → (farT⁺ ρ ε 0<ε -ℚ ρ) *ℚ ε ≡ ρ *ℚ ρ
farT⁺-gap ρ ε 0<ε = farT-gap ρ ε {{nonZero⁺ 0<ε}}

farT⁺-> : ∀ ρ ε (0<ε : 0ℚ <ℚ ε) → 0ℚ <ℚ ρ → ρ <ℚ farT⁺ ρ ε 0<ε
farT⁺-> ρ ε 0<ε 0<ρ = farT-> ρ ε {{nonZero⁺ 0<ε}} 0<ρ 0<ε

------------------------------------------------------------------------
-- Perimeter monotonicity (named hypothesis)

PerMono : (K : OrderedDomain) (E : Embedding K) → Set
PerMono K E = ∀ (P Q : Polygon) (p q : Vec) {pp pq : OrderedDomain.Carrier K} →
  NonCollinear (vertices p (edges P)) →
  (∀ {z} → z ∈ vertices p (edges P) → Conv (∈L (vertices q (edges Q))) z) →
  Per group lengths (edges P) pp → Per group lengths (edges Q) pq → OrderedDomain._≤_ K pp pq
  where open Lengths K E using (group; lengths)

------------------------------------------------------------------------
-- Limit step: no infinitesimals (uses no perimeter hypothesis)

module LimitStep (K : OrderedDomain) (E : Embedding K) where
  open OrderedDomain K using (Carrier; _≤_; _+_; -_; +-mono-≤)
  open Lemmas K hiding (_<_)
  open Embedding E using (ι)
  open Lengths K E using (group)

  private module LK = Lemmas K

  -- x + x ≤ y + y implies x ≤ y.
  double-≤ : ∀ {x y} → x + x ≤ y + y → x ≤ y
  double-≤ {x} {y} h with LK.<-cmp x y
  ... | tri< x<y _ _ = LK.<⇒≤ x<y
  ... | tri≈ _ x≡y _ = ≤-reflexive x≡y
  ... | tri> _ _ y<x = ⊥-elim (LK.<-irrefl refl (LK.<-≤-trans (LK.+-mono-<-≤ y<x (LK.<⇒≤ y<x)) h))

  limit : NoInfinitesimals (Lengths.group K E) (Embedding.ι E) → ∀ {a b} → (∀ q → 0ℚ <ℚ q → a ≤ b + ι q) → a ≤ b
  limit NI {a} {b} h = ≤-trans (≤-reflexive (solve 2 (λ a b → a := ((a :+ (:- b)) :+ b)) refl a b))
    (≤-trans (+-mono-≤ (NI (a + - b) c≤) (≤-refl {b}))
      (≤-reflexive (+-identityˡ b)))
    where
    open S using (solve; _:+_; :-_; _:=_)
    c≤ : ∀ q → 0ℚ <ℚ q → a + - b ≤ ι q
    c≤ q 0<q = ≤-trans (+-mono-≤ (h q 0<q) (≤-refl { - b }))
      (≤-reflexive (solve 2 (λ b x → ((b :+ x) :+ (:- b)) := x) refl b (ι q)))

module Setting (K : OrderedDomain) (E : Embedding K) (PM : PerMono K E) where
  open OrderedDomain K using (Carrier; _≤_; _+_; -_; +-mono-≤)
  open Lemmas K hiding (_<_)
  open Embedding E using (ι)

  open Lengths K E using (IsLenK; group; lengths)
  private module LK = Lemmas K
  open LimitStep K E public using (limit; double-≤)

  -- A convex polygon with the vertices among the sites Z whose hull contains Z.
  record HullData (Z : List Vec) : Set where
    field
      poly : Polygon
      start : Vec
      pp W : Carrier
      sites : ∀ {z} → z ∈ vertices start (edges poly) → z ∈ Z
      covers : ∀ {z} → z ∈ Z → Conv (∈L (vertices start (edges poly))) z
      noncol : NonCollinear (vertices start (edges poly))
      per : Per group lengths (edges poly) pp
      half : W + W ≡ pp

  open HullData public

  -- Perimeter monotonicity on half perimeters: Z ⊆ Z' gives W_Z ≤ W_Z'.
  W-mono : ∀ {Z Z'} → (∀ {z} → z ∈ Z → z ∈ Z') → (A : HullData Z) (B : HullData Z') → W A ≤ W B
  W-mono sub A B = double-≤ (subst₂ _≤_ (sym (half A)) (sym (half B))
    (PM (poly A) (poly B) (start A) (start B) (noncol A)
      (λ m → covers B (sub (sites A m))) (per A) (per B)))

  -- The square of half-side ρ about (cx, cy) contains S.
  InSquare : (cx cy ρ : ℚ) → List Vec → Set
  InSquare cx cy ρ S = ∀ {x y} → (x , y) ∈ S →
    (cx -ℚ ρ ≤ℚ x × x ≤ℚ cx +ℚ ρ) × (cy -ℚ ρ ≤ℚ y × y ≤ℚ cy +ℚ ρ)

  -- The half perimeter of the hull of S ∪ {L, R} is at most that of the hexagon.
  width≤hexagon : ∀ cx cy ρ t (0<ρ : 0ℚ <ℚ ρ) (ρ<t : ρ <ℚ t) S → InSquare cx cy ρ S →
    ∀ {a} → IsLenK (t -ℚ ρ , ρ) a →
    (B : HullData (S ++ L cx cy ρ t 0<ρ ρ<t ∷ R cx cy ρ t 0<ρ ρ<t ∷ [])) →
    W B ≤ ι (ρ +ℚ ρ) + (a + a)
  width≤hexagon cx cy ρ t 0<ρ ρ<t S inbox {a} la B = double-≤
    (subst (_≤ (ι (ρ +ℚ ρ) + (a + a)) + (ι (ρ +ℚ ρ) + (a + a))) (sym (half B))
      (PM (poly B) (hexagon ρ t 0<ρ ρ<t) (start B) (SW cx cy ρ t 0<ρ ρ<t) (noncol B)
        (λ m → far-in-hull cx cy ρ t 0<ρ ρ<t S inbox (sites B m)) (per B)
        (hexagon-per K E ρ t 0<ρ ρ<t la)))

  -- Hypotheses of FarPointBound at t = ρ + ρ²/ε, with the price comparison Δ ≤ Δ_S.
  record Augmented (cx cy ρ : ℚ) (0<ρ : 0ℚ <ℚ ρ) (S : List Vec) (ΔS : Carrier)
                   (ε : ℚ) (0<ε : 0ℚ <ℚ ε) : Set where
    private
      t = farT⁺ ρ ε 0<ε
      ρ<t = farT⁺-> ρ ε 0<ε 0<ρ
    field
      a : Carrier
      len : IsLenK (t -ℚ ρ , ρ) a
      hull : HullData (S ++ L cx cy ρ t 0<ρ ρ<t ∷ R cx cy ρ t 0<ρ ρ<t ∷ [])
      Δ T : Carrier
      wire : T ≡ ι (t +ℚ t)
      grows : T ≤ Δ
      Δ≤ΔS : Δ ≤ ΔS

  module _ {cx cy ρ : ℚ} {0<ρ : 0ℚ <ℚ ρ} {S : List Vec} {ΔS : Carrier}
           (inbox : InSquare cx cy ρ S) (HS : HullData S)
           {ε : ℚ} {0<ε : 0ℚ <ℚ ε} (A : Augmented cx cy ρ 0<ρ S ΔS ε 0<ε) where
    private
      module A = Augmented A
      t = farT⁺ ρ ε 0<ε
      ρ<t = farT⁺-> ρ ε 0<ε 0<ρ
      W′ = W A.hull
      open S using (solve; _:+_; :-_; _:=_)

    -- FarPointBound with b = ε: W′ − Δ ≤ ι ε.
    excess-ε : W′ + - A.Δ ≤ ι ε
    excess-ε = FPB.far-point-excess K E ρ t ε 0<ρ ρ<t (farT⁺-gap ρ ε 0<ε) A.len
      (width≤hexagon cx cy ρ t 0<ρ ρ<t S inbox A.len A.hull) A.wire A.grows

    -- The bound for S itself: W_S ≤ Δ_S + ι ε.
    a10-ε : W HS ≤ ΔS + ι ε
    a10-ε = ≤-trans (W-mono (λ m → ∈-++⁺ˡ m) HS A.hull)
      (≤-trans (≤-reflexive (solve 2 (λ w d → w := ((w :+ (:- d)) :+ d)) refl W′ A.Δ))
        (≤-trans (+-mono-≤ excess-ε A.Δ≤ΔS)
          (≤-reflexive (+-comm (ι ε) ΔS))))


  -- A.10, conditional on PerMono and on Augmented at every rational ε > 0.
  a10 : NoInfinitesimals group ι → ∀ {cx cy ρ} {0<ρ : 0ℚ <ℚ ρ} {S ΔS} → InSquare cx cy ρ S → (HS : HullData S) →
    (∀ ε (0<ε : 0ℚ <ℚ ε) → Augmented cx cy ρ 0<ρ S ΔS ε 0<ε) → W HS ≤ ΔS
  a10 NI inbox HS fam = limit NI (λ q 0<q → a10-ε inbox HS (fam q 0<q))

-- In every radical tower the limit step holds unconditionally.
module Tower (ps : List ℚ) (G : Good ps) (PM : PerMono (Level.K (tower ps G)) (Level.embedding (tower ps G))) where
  open Setting (Level.K (tower ps G)) (Level.embedding (tower ps G)) PM

  a10-tower : ∀ {cx cy ρ} {0<ρ : 0ℚ <ℚ ρ} {S ΔS} → InSquare cx cy ρ S → (HS : HullData S) →
    (∀ ε (0<ε : 0ℚ <ℚ ε) → Augmented cx cy ρ 0<ρ S ΔS ε 0<ε) →
    OrderedDomain._≤_ (Level.K (tower ps G)) (W HS) ΔS
  a10-tower = a10 (radical-noinf ps G)
