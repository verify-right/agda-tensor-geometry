{-# OPTIONS --safe --without-K #-}
-- Non-collinear A.10 in an ordered domain M with total lengths, from the edge-cut trace.
--
-- Eto, The Integers We Thought We Knew, Lemma A.10:
-- https://hexagonmath.org/pdf/2612.04265v1#page=45
--
-- `ExcessCompare` in M,  W_S + δ S′ ≤ W_S′ + δ S  (S′ = S ∪ {L, R}),
-- is the output of Arithmetic.EdgeCutLists.Over.a10-edge′, e S ≤ e S′ with
-- e = wL − δL, once the width wL of the hull polygon is identified with the half
-- perimeter measured in M:
--   wL-measured   wL (x ∷ ys) ≡ Measured.W (measured-total R) for every RatHull R of x ∷ ys
--                 (Arithmetic.PolygonHullWidth.per-hull).
-- M is a parameter; Arithmetic.A10RadEdge instantiates M := Rad.
--
-- Hypotheses of `Edge.a10-edge-total`, besides the square, a non-collinear x ∷ xs and
-- rational hulls RS, RB ε:
--   δL, ListPrice   a price on lists with the laws of Arithmetic.ListPrice;
--   Hy              Arithmetic.EdgeCutLists.Over.Hyp (A9 and geom);
--   mono-empty      δL [] ≤ δL Z (monotonicity at the empty list; `grows` needs a member);
--   wire            δL {L, R} = ι(2t).
open import Arithmetic.A10Final using (measured-tower; measured-of)
open import Arithmetic.A10Finite using (RatHull; Measured; InSquare; far-set; poly; start; sites; covers)
open import Arithmetic.A10Limit using (HasRoots; module Limit)
open import Arithmetic.A10Trace using (farT⁺; farT⁺->)
open import Arithmetic.A9Induction using (module Over‴)
open import Arithmetic.ClipPerimeter using (per-total)
open import Arithmetic.ConvexCalculus using (module Calc)
open import Arithmetic.EdgeCutGeometry using (hull-sub)
open import Arithmetic.EdgeCutLists using (module Over)
open import Arithmetic.FarPointHexagon using (L; R)
open import Arithmetic.FiniteLengthTower using (finite-tower)
open import Arithmetic.Halving using (DistribOverSum)
open import Arithmetic.HullPolygon using (HullRep; hullPolygon)
import Arithmetic.ListPrice as LP
open import Arithmetic.NoInfinitesimals using (NoInfinitesimals)
open import Arithmetic.OrderedDomain using (OrderedDomain; module Lemmas)
open import Arithmetic.OrderedDomainLength using (Embedding; module Lengths)
open import Arithmetic.PlanarEdgeSeparation using (NonCollinear)
open import Arithmetic.PolygonHullWidth using (per-hull; HullIncl)
open import Arithmetic.PolygonWidth using (perF-Per; perF)
open import Arithmetic.ProjectionChain using (Vec; edges)
open import Arithmetic.WalkTelescope using (QPlane)
open import Algebra.Structures using (IsCommutativeRing)
open import Data.List.Base using (List; _∷_; _++_; [])
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Membership.Propositional.Properties using (∈-++⁺ˡ)
open import Data.List.Relation.Unary.Any using (here)
open import Data.Product.Base using (Σ; _,_; proj₁; proj₂)
open import Data.Rational.Base as ℚ using (ℚ; 0ℚ; ½) renaming (_<_ to _<ℚ_; _+_ to _+ℚ_)
import Data.Rational.Properties as Q
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; subst₂)

module Arithmetic.A10EdgeTotal (M : OrderedDomain) (EM : Embedding M)
  (NI : NoInfinitesimals (Lengths.group M EM) (Embedding.ι EM)) (hr : HasRoots M EM)
  (total : ∀ v → Σ (OrderedDomain.Carrier M) (Lengths.IsLenK M EM v)) where

open Calc QPlane using (conv-mono; conv-idem)

private
  module RD = OrderedDomain M
  module Len = Lengths M EM
  open Embedding EM using (ι)
  G = Len.group
  Lg = Len.lengths
  Sc = Len.scaling

  D : DistribOverSum G Sc
  D a x y = IsCommutativeRing.distribˡ RD.isCommutativeRing (ι a) x y

  ℓ : Vec → RD.Carrier
  ℓ e = proj₁ (total e)

  isℓ : ∀ e → Len.IsLenK e (ℓ e)
  isℓ e = proj₂ (total e)

-- The half perimeter of every rational hull, from total lengths.
measured-total : ∀ {Z} (R : RatHull Z) → Measured M EM R
measured-total R = measured-of M EM R (proj₂ (per-total G Lg total (edges (poly R))))

-- e S ≤ e S′ gives W_S + δ S′ ≤ W_S′ + δ S.
module ExcessLemma where
  open RD using (_≤_; _+_; -_; +-mono-≤)
  open Lemmas M hiding (_<_)

  excess⇒compare : ∀ {s s′ d d′} → s + - d ≤ s′ + - d′ → s + d′ ≤ s′ + d
  excess⇒compare {s} {s′} {d} {d′} h =
    ≤-trans (≤-reflexive (solve 3 (λ s d d′ → (s :+ d′) := (((s :+ (:- d)) :+ d′) :+ d)) refl s d d′))
    (≤-trans (+-mono-≤ (+-mono-≤ h ≤-refl) ≤-refl)
      (≤-reflexive (solve 3 (λ s′ d d′ → (((s′ :+ (:- d′)) :+ d′) :+ d) := (s′ :+ d)) refl s′ d d′)))
    where open S using (solve; _:+_; :-_; _:=_)

module _ (δL : List Vec → RD.Carrier) (P : LP.ListPrice G δL) where
  private module O = Over G Lg Sc D Len.homogeneous ℓ isℓ total δL P

  -- The width of the hull polygon is the half perimeter measured in M.
  wL-measured : ∀ {x ys} (Rh : RatHull (x ∷ ys)) → O.wL (x ∷ ys) ≡ Measured.W (measured-total Rh)
  wL-measured {x} {ys} Rh = trans (cong (λ a → ι ½ RD.* a) per-eq)
    (cong (λ c → ι c RD.* Measured.pp (measured-total Rh)) (sym (Q.*-identityʳ ½)))
    where
    hp = hullPolygon x ys
    PQ : HullIncl (HullRep.poly hp) (HullRep.base hp) (poly Rh) (start Rh)
    PQ c = conv-idem (conv-mono (λ m → covers Rh m) (HullRep.from hp c))
    QP : HullIncl (poly Rh) (start Rh) (HullRep.poly hp) (HullRep.base hp)
    QP c = HullRep.to hp (conv-mono (λ m → sites Rh m) c)
    per-eq : perF G Lg Sc D ℓ isℓ (edges (HullRep.poly hp)) ≡ Measured.pp (measured-total Rh)
    per-eq = per-hull {HullRep.poly hp} {HullRep.base hp} {poly Rh} {start Rh} PQ QP G Lg Sc Len.homogeneous
      (perF-Per G Lg Sc D ℓ isℓ (edges (HullRep.poly hp))) (Measured.per (measured-total Rh))

  -- The comparison for any two lists with rational hulls; no far points occur here.
  compare : O.Hyp → ∀ {x xs y ys} → NonCollinear (x ∷ xs) → (∀ {z} → z ∈ (x ∷ xs) → z ∈ (y ∷ ys)) →
    (R : RatHull (x ∷ xs)) (R′ : RatHull (y ∷ ys)) →
    Measured.W (measured-total R) RD.+ δL (y ∷ ys) RD.≤ Measured.W (measured-total R′) RD.+ δL (x ∷ xs)
  compare Hy {x} {xs} {y} {ys} nc sub R R′ =
    subst₂ (λ a b → a RD.+ δL (y ∷ ys) RD.≤ b RD.+ δL (x ∷ xs)) (wL-measured R) (wL-measured R′)
      (ExcessLemma.excess⇒compare {O.wL (x ∷ xs)} {O.wL (y ∷ ys)} {δL (x ∷ xs)} {δL (y ∷ ys)}
        (O.a10-edge′ Hy {x ∷ xs} {y ∷ ys} nc (hull-sub sub)))

  -- The same comparison from the hypotheses of Arithmetic.A9Induction.Hyp‴ (leaf laws, price laws,
  -- converse laws, crossing edges) instead of `O.Hyp`; Lemma A.9 is then derived.
  compare‴ : Over‴.Hyp‴ G Lg Sc D Len.homogeneous ℓ isℓ total δL P →
    ∀ {x xs y ys} → NonCollinear (x ∷ xs) → (∀ {z} → z ∈ (x ∷ xs) → z ∈ (y ∷ ys)) →
    (R : RatHull (x ∷ xs)) (R′ : RatHull (y ∷ ys)) →
    Measured.W (measured-total R) RD.+ δL (y ∷ ys) RD.≤ Measured.W (measured-total R′) RD.+ δL (x ∷ xs)
  compare‴ Hy {x} {xs} {y} {ys} nc sub R R′ =
    subst₂ (λ a b → a RD.+ δL (y ∷ ys) RD.≤ b RD.+ δL (x ∷ xs)) (wL-measured R) (wL-measured R′)
      (ExcessLemma.excess⇒compare {O.wL (x ∷ xs)} {O.wL (y ∷ ys)} {δL (x ∷ xs)} {δL (y ∷ ys)}
        (Over‴.a10-edge‴ G Lg Sc D Len.homogeneous ℓ isℓ total δL P Hy {x ∷ xs} {y ∷ ys} nc (hull-sub sub)))

  -- The limit ε → 0. `Limit` is applied directly: a local copy `module Lim = Limit M …` makes the checker
  -- unfold the towers K_ε when it compares the types of the lengths, and the check does not finish.
  limit : ∀ (cx cy ρ : ℚ) (0<ρ : 0ℚ <ℚ ρ) (S : List Vec) (inbox : InSquare cx cy ρ S)
    (RS : RatHull S) (RB : ∀ ε (0<ε : 0ℚ <ℚ ε) → RatHull (far-set cx cy ρ 0<ρ S ε 0<ε))
    (mono : ∀ {Z Z′} → (∀ {z} → z ∈ Z → z ∈ Z′) → δL Z RD.≤ δL Z′)
    (wire : ∀ ε (0<ε : 0ℚ <ℚ ε) → δL (L cx cy ρ (farT⁺ ρ ε 0<ε) 0<ρ (farT⁺-> ρ ε 0<ε 0<ρ)
              ∷ R cx cy ρ (farT⁺ ρ ε 0<ε) 0<ρ (farT⁺-> ρ ε 0<ε 0<ρ) ∷ []) ≡ ι (farT⁺ ρ ε 0<ε +ℚ farT⁺ ρ ε 0<ε)) →
    (∀ ε (0<ε : 0ℚ <ℚ ε) → Measured.W (measured-total RS) RD.+ δL (far-set cx cy ρ 0<ρ S ε 0<ε)
      RD.≤ Measured.W (measured-total (RB ε 0<ε)) RD.+ δL S) →
    Measured.W (measured-total RS) RD.≤ δL S
  limit cx cy ρ 0<ρ S inbox RS RB mono wire compare′ = Limit.a10-measured M EM NI hr cx cy ρ 0<ρ S inbox RS RB δL mono wire
    (Limit.tower-measured M EM NI hr cx cy ρ 0<ρ S inbox RS RB
      (λ ε 0<ε → measured-tower cx cy ρ 0<ρ S inbox ε 0<ε RS (RB ε 0<ε) (finite-tower _)))
    (λ ε 0<ε → measured-total (RB ε 0<ε)) (measured-total RS) compare′

  module Edge (cx cy ρ : ℚ) (0<ρ : 0ℚ <ℚ ρ) (x : Vec) (xs : List Vec) (nc : NonCollinear (x ∷ xs))
    (inbox : InSquare cx cy ρ (x ∷ xs)) (Hy : O.Hyp)
    (RS : RatHull (x ∷ xs)) (RB : ∀ ε (0<ε : 0ℚ <ℚ ε) → RatHull (far-set cx cy ρ 0<ρ (x ∷ xs) ε 0<ε))
    (mono-empty : ∀ Z → δL [] RD.≤ δL Z)
    (wire : ∀ ε (0<ε : 0ℚ <ℚ ε) → δL (L cx cy ρ (farT⁺ ρ ε 0<ε) 0<ρ (farT⁺-> ρ ε 0<ε 0<ρ)
              ∷ R cx cy ρ (farT⁺ ρ ε 0<ε) 0<ρ (farT⁺-> ρ ε 0<ε 0<ρ) ∷ []) ≡ ι (farT⁺ ρ ε 0<ε +ℚ farT⁺ ρ ε 0<ε)) where

    S : List Vec
    S = x ∷ xs

    mono : ∀ {Z Z′} → (∀ {z} → z ∈ Z → z ∈ Z′) → δL Z RD.≤ δL Z′
    mono {[]} _ = mono-empty _
    mono {z ∷ _} f = LP.ListPrice.grows P (here refl) f

    -- ExcessCompare in M.
    compare′ : ∀ ε (0<ε : 0ℚ <ℚ ε) →
      Measured.W (measured-total RS) RD.+ δL (far-set cx cy ρ 0<ρ S ε 0<ε)
        RD.≤ Measured.W (measured-total (RB ε 0<ε)) RD.+ δL S
    compare′ ε 0<ε = compare Hy {x} {xs} {x} nc (λ m → ∈-++⁺ˡ m) RS (RB ε 0<ε)

    -- Lemma A.10 for non-collinear S: W_S ≤ δ S.
    a10-edge-total : Measured.W (measured-total RS) RD.≤ δL S
    a10-edge-total = limit cx cy ρ 0<ρ S inbox RS RB mono wire compare′
