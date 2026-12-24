{-# OPTIONS --safe --without-K #-}
-- The segment case of the half-perimeter width wL, and AddPoint for wL from HalfMono alone.
--
-- Arithmetic.WListAddPoint reduces `AddPoint` to `Segment`:
--   (width-segment) if the hull polygon vertices of a ∷ as are collinear, then
--                   wL (a ∷ as) = ‖q − p‖ for two points p, q of the list;
--   (diameter)      ‖q − p‖ ≤ wL B for p, q ∈ B.
-- Both hold for every length structure with `HalfMono`.
--
-- width-segment. Collinear vertices Z have an extreme pair p, q (Arithmetic.PlanarHullCollinear):
-- Z ⊆ [p, q]. The hull of a ∷ as is the hull of Z (Arithmetic.HullPolygon), so it is conv {p, q},
-- and wL {p, q} = ‖q − p‖ (Arithmetic.TriplePriceLeaf.pair-wL, with the zero price).
--
-- diameter. Let Z = vertices of the hull polygon of B.
--   Z collinear: B ⊆ [p, q] and wL B = ‖q − p‖; points of a segment are at distance ≤ ‖q − p‖
--     (split-additive).
--   Z not collinear: for p, q ∈ B pick r ∈ B with orient p q r ≠ 0. The triangle {p, q, r} is a
--     sublist of B with noncollinear vertices, so wL {p, q, r} ≤ wL B (wL-mono), and
--     ‖q − p‖ ≤ wL {p, q, r} = ½ ⊙ perimeter by the triangle inequality. Such an r exists among
--     three noncollinear points x, y, z of Z unless p = q or x, y, z lie on the line pq
--     (Arithmetic.SegmentCollinear.line3). If p = q, ‖q − p‖ = 0 ≤ ‖y − x‖ ≤ wL {x, y, z}.
--
-- Theorem `segment`.   HalfMono → Segment.
-- Theorem `addPoint-total`.  HalfMono → AddPoint.
open import Arithmetic.ConvexSplit using (Point; add; diff; scale)
open import Arithmetic.Halving using (DistribOverSum)
open import Arithmetic.LengthHomogeneity using (Homogeneous; split-additive)
open import Arithmetic.LengthLaws using (LengthLaws; neg)
open import Arithmetic.OrderedGroup using (OrderedAbelianGroup; Scaling)
open import Level using () renaming (zero to lzero)
module Arithmetic.WListSegment
  (G : OrderedAbelianGroup lzero lzero) (L : LengthLaws G) (S : Scaling G)
  (D : DistribOverSum G S) (H : Homogeneous G L S)
  (ℓ : Point → OrderedAbelianGroup.Carrier G) (isℓ : ∀ e → LengthLaws.IsLen L e (ℓ e)) where

open import Arithmetic.EdgeCutGeometry using (hull-sub)
open import Arithmetic.HullPolygon using (HullRep; hullPolygon; hullPolygon-vertices)
open import Arithmetic.ListPrice G using (ListPrice)
open import Arithmetic.ListWidthChain using (module Chain)
open import Arithmetic.Orientation using (orient; orient-same₁)
open import Arithmetic.PlanarEdgeSeparation using (NonCollinear)
open import Arithmetic.PlanarHull using (InHull; hull-point; hull-seg)
open import Arithmetic.PlanarHullCollinear using (Collinear; ExtremePair; extreme-pair; hull⊆seg; ¬nc⇒collinear; nc?)
open import Arithmetic.PlanarSeparationInstance using (hull→conv; conv→hull)
open import Arithmetic.PolygonPerimeter using (module Width)
open import Arithmetic.ProjectionChain using (vertices; edges)
open import Arithmetic.Segment using (Seg)
open import Arithmetic.SegmentCollinear using (line3; seg3; _≟P_)
open import Arithmetic.TriplePriceLeaf using (pair-wL; tri-wL)
import Arithmetic.WListAddPoint as WAP
import Arithmetic.WListMono as WM
import Arithmetic.WListPrice as WLP
open import Data.Empty using (⊥-elim)
open import Data.List.Base using (List; []; _∷_)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Product.Base using (_×_; _,_; ∃; proj₁; proj₂)
import Data.Rational.Base as R
open import Data.Rational.Base using (ℚ; 0ℚ; 1ℚ)
import Data.Rational.Properties as Q
open import Data.Rational.Tactic.RingSolver using (solve-∀)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst; subst₂)
open import Relation.Nullary.Decidable using (Dec; yes; no)
open import Relation.Nullary.Negation using (¬_)

open OrderedAbelianGroup G using (_≤_; _+_; 0#; ≤-refl; ≤-reflexive; ≤-trans; +-mono-≤; +-identityʳ)
open Scaling S using (_⊙_)
open WLP G L S D H ℓ isℓ using (wL; wL-hull; AddPoint)
open WM G L S D H ℓ isℓ using (wL-mono; HalfMono; Zs)
open WAP G L S D H ℓ isℓ using (Segment; ¬NC)
open Chain G L S D H ℓ isℓ using (T; ℓ-sym)
open Width G L S D using (W; segment-W)

------------------------------------------------------------------------
-- The zero price, to reach the price-free facts pair-wL and tri-wL.

private
  total : ∀ v → ∃ λ a → LengthLaws.IsLen L v a
  total v = ℓ v , isℓ v

  δ0 : List Point → OrderedAbelianGroup.Carrier G
  δ0 _ = 0#

  P0 : ListPrice δ0
  P0 = record { hull-inv = λ _ _ → refl ; point = λ _ → refl ; grows = λ _ _ → ≤-refl
              ; sub = λ _ _ _ → ≤-refl }

-- wL {p, q} = ‖q − p‖.
pair : ∀ p q → wL (p ∷ q ∷ []) ≡ ℓ (diff q p)
pair = pair-wL G L S D H ℓ isℓ total δ0 P0

-- wL of a nondegenerate triangle.
tri : ∀ {a b c} → ¬ (orient a b c ≡ 0ℚ) → wL (a ∷ b ∷ c ∷ []) ≡ W (T a b c)
tri {a} {b} {c} n = tri-wL G L S D H ℓ isℓ total δ0 P0 {a} {b} {c} n

------------------------------------------------------------------------
-- The vertices of the hull polygon

vertex-head : ∀ p E → p ∈ vertices p E
vertex-head p [] = here refl
vertex-head p (e ∷ es) = here refl

-- a ∷ as and its hull-polygon vertices have the same hull.
zs-hull⁺ : ∀ a as {x} → InHull (a ∷ as) x → InHull (Zs a as) x
zs-hull⁺ a as h = conv→hull (HullRep.to (hullPolygon a as) (hull→conv h))

zs-hull⁻ : ∀ a as {x} → InHull (Zs a as) x → InHull (a ∷ as) x
zs-hull⁻ a as h = conv→hull (HullRep.from (hullPolygon a as) (hull→conv h))

-- Collinear vertices: an extreme segment [p, q] holds the list, and wL is its length.
record ColData (a : Point) (as : List Point) : Set where
  field
    p q : Point
    p∈ : p ∈ (a ∷ as)
    q∈ : q ∈ (a ∷ as)
    on : ∀ {x} → x ∈ (a ∷ as) → Seg p q x
    width : wL (a ∷ as) ≡ ℓ (diff q p)

col-data : ∀ a as → ¬NC (Zs a as) → ColData a as
col-data a as ¬nc = go (extreme-pair col (vertex-head _ _))
  where
  col : Collinear (Zs a as)
  col = ¬nc⇒collinear ¬nc
  go : ∃ (λ p → ∃ λ q → ExtremePair (Zs a as) p q) → ColData a as
  go (p , q , ep@(p∈Z , q∈Z , _)) = record
    { p = p ; q = q
    ; p∈ = hullPolygon-vertices a as p∈Z
    ; q∈ = hullPolygon-vertices a as q∈Z
    ; on = λ {x} m → hull⊆seg col ep (zs-hull⁺ a as (hull-point m))
    ; width = trans (wL-hull {a ∷ as} {p ∷ q ∷ []} (λ h → hull-seg (here refl) (there (here refl)) (hull⊆seg col ep (zs-hull⁺ a as h)))
                       (λ h → zs-hull⁻ a as (hull-sub {p ∷ q ∷ []} {Zs a as}
                         (λ { (here refl) → p∈Z ; (there (here refl)) → q∈Z }) h)))
                (pair p q) }

-- Theorem (first field of Segment).
width-segment : ∀ a as → ¬NC (Zs a as) →
  ∃ λ p → ∃ λ q → p ∈ (a ∷ as) × q ∈ (a ∷ as) × wL (a ∷ as) ≡ ℓ (diff q p)
width-segment a as ¬nc = ColData.p c , ColData.q c , ColData.p∈ c , ColData.q∈ c , ColData.width c
  where c = col-data a as ¬nc

-- A list with a noncollinear triple has noncollinear hull-polygon vertices.
private
  nc-dec : ∀ a as {x y z} → Dec (NonCollinear (Zs a as)) → x ∈ (a ∷ as) → y ∈ (a ∷ as) → z ∈ (a ∷ as) →
    ¬ (orient x y z ≡ 0ℚ) → NonCollinear (Zs a as)
  nc-dec a as (yes nc) _ _ _ _ = nc
  nc-dec a as {x} {y} {z} (no ¬nc) mx my mz n = ⊥-elim (n (seg3 {ColData.p cd} {ColData.q cd} {x} {y} {z} (ColData.on cd mx) (ColData.on cd my) (ColData.on cd mz)))
    where cd = col-data a as ¬nc

nc-tri : ∀ a as {x y z} → x ∈ (a ∷ as) → y ∈ (a ∷ as) → z ∈ (a ∷ as) →
  ¬ (orient x y z ≡ 0ℚ) → NonCollinear (Zs a as)
nc-tri a as = nc-dec a as (nc? (Zs a as))

------------------------------------------------------------------------
-- Points of a segment

private
  diff-eq : ∀ s t a c → diff (add a (scale t (diff c a))) (add a (scale s (diff c a))) ≡ scale (t R.- s) (diff c a)
  diff-eq s t (a₁ , a₂) (c₁ , c₂) = cong₂ _,_ (go s t a₁ c₁) (go s t a₂ c₂)
    where
    go : ∀ s t a c → (a R.+ t R.* (c R.- a)) R.- (a R.+ s R.* (c R.- a)) ≡ (t R.- s) R.* (c R.- a)
    go = solve-∀
    open import Data.Product.Base using (_,_)

  scale-le : ∀ {u} e → 0ℚ R.≤ u → u R.≤ 1ℚ → ℓ (scale u e) ≤ ℓ e
  scale-le {u} e 0≤u u≤1 =
    ≤-trans (≤-reflexive (sym (+-identityʳ x)))
      (≤-trans (+-mono-≤ ≤-refl (LengthLaws.len-nonneg L (isℓ (scale (1ℚ R.- u) e)))) (≤-reflexive (sym eq)))
    where
    x = ℓ (scale u e)
    eq = split-additive G L S H 0≤u u≤1 (isℓ e) (isℓ (scale u e)) (isℓ (scale (1ℚ R.- u) e))

  ordered : ∀ a c s t → 0ℚ R.≤ s → s R.≤ t → t R.≤ 1ℚ →
    ℓ (diff (add a (scale t (diff c a))) (add a (scale s (diff c a)))) ≤ ℓ (diff c a)
  ordered a c s t 0≤s s≤t t≤1 = subst (_≤ ℓ (diff c a)) (cong ℓ (sym (diff-eq s t a c))) (scale-le (diff c a) 0≤d d≤1)
    where
    0≤d : 0ℚ R.≤ t R.- s
    0≤d = Q.≤-trans (Q.≤-reflexive (sym (Q.+-inverseʳ s))) (Q.+-monoˡ-≤ (R.- s) s≤t)
    d≤1 : t R.- s R.≤ 1ℚ
    d≤1 = Q.≤-trans (Q.+-mono-≤ t≤1 (Q.neg-antimono-≤ 0≤s)) (Q.≤-reflexive (Q.+-identityʳ 1ℚ))

-- Two points of a segment are at distance at most the length of the segment.
seg-le : ∀ {a c p q} → Seg a c p → Seg a c q → ℓ (diff q p) ≤ ℓ (diff c a)
seg-le {a} {c} (s , 0≤s , s≤1 , refl) (t , 0≤t , t≤1 , refl) with Q.≤-total s t
... | inj₁ s≤t = ordered a c s t 0≤s s≤t t≤1
... | inj₂ t≤s = subst (_≤ ℓ (diff c a)) (ℓ-sym (add a (scale s (diff c a))) (add a (scale t (diff c a))))
  (ordered a c t s 0≤t t≤s s≤1)

------------------------------------------------------------------------
-- The triangle

-- ‖b − a‖ ≤ wL {a, b, c} for a nondegenerate triangle.
tri-diam : HalfMono → ∀ {a b c} → ¬ (orient a b c ≡ 0ℚ) → ℓ (diff b a) ≤ wL (a ∷ b ∷ c ∷ [])
tri-diam half {a} {b} {c} n = subst (ℓ (diff b a) ≤_) (sym (tri {a} {b} {c} n)) (HalfMono-step doubled)
  where
  u = ℓ (diff b a)
  -- ‖b − a‖ ≤ ‖b − c‖ + ‖c − a‖
  tri-ineq : u ≤ ℓ (diff c b) + ℓ (diff a c)
  tri-ineq = subst₂′ (LengthLaws.len-triangle L {diff b c} {diff c a} (isℓ (diff b c)) (isℓ (diff c a)) (subst (λ v → LengthLaws.IsLen L v u) (sym (diffsum b c a)) (isℓ (diff b a))))
    where
    diffsum : ∀ b c a → add (diff b c) (diff c a) ≡ diff b a
    diffsum (b₁ , b₂) (c₁ , c₂) (a₁ , a₂) = cong₂ _,_ (go b₁ c₁ a₁) (go b₂ c₂ a₂)
      where
      go : ∀ b c a → (b R.- c) R.+ (c R.- a) ≡ b R.- a
      go = solve-∀
    subst₂′ : u ≤ ℓ (diff b c) + ℓ (diff c a) → u ≤ ℓ (diff c b) + ℓ (diff a c)
    subst₂′ h = subst₂ (λ x y → u ≤ x + y) (ℓ-sym b c) (ℓ-sym c a) h
  doubled : (u + (u + 0#)) ≤ T a b c
  doubled = +-mono-≤ ≤-refl (≤-trans (≤-reflexive (+-identityʳ u)) (≤-trans tri-ineq (≤-reflexive (cong (ℓ (diff c b) +_) (sym (+-identityʳ (ℓ (diff a c))))))))
  HalfMono-step : (u + (u + 0#)) ≤ T a b c → u ≤ W (T a b c)
  HalfMono-step h = subst (_≤ W (T a b c)) (segment-W (isℓ (diff b a))) (half h)

------------------------------------------------------------------------
-- The diameter

private
  ℓ-zero : ∀ p → ℓ (diff p p) ≡ 0#
  ℓ-zero (p₁ , p₂) = LengthLaws.len-unique L (isℓ _)
    (subst (λ v → LengthLaws.IsLen L v 0#) (cong₂ _,_ (sym (Q.+-inverseʳ p₁)) (sym (Q.+-inverseʳ p₂))) (LengthLaws.len-zero L))

  sub3 : ∀ {p q r b : Point} {bs : List Point} → p ∈ (b ∷ bs) → q ∈ (b ∷ bs) → r ∈ (b ∷ bs) →
    ∀ {z : Point} → z ∈ (p ∷ q ∷ r ∷ []) → z ∈ (b ∷ bs)
  sub3 mp mq mr (here refl) = mp
  sub3 mp mq mr (there (here refl)) = mq
  sub3 mp mq mr (there (there (here refl))) = mr

-- A point r of B off the line pq bounds ‖q − p‖ by wL B.
via : HalfMono → ∀ b bs {p q r} → p ∈ (b ∷ bs) → q ∈ (b ∷ bs) → r ∈ (b ∷ bs) →
  ¬ (orient p q r ≡ 0ℚ) → ℓ (diff q p) ≤ wL (b ∷ bs)
via half b bs {p} {q} {r} mp mq mr n =
  ≤-trans (tri-diam half {p} {q} {r} n) (wL-mono half p (q ∷ r ∷ []) b bs (nc-tri p (q ∷ r ∷ []) {p} {q} {r} (here refl) (there (here refl)) (there (there (here refl))) n) (sub3 {p} {q} {r} {b} {bs} mp mq mr))

-- Z not collinear: three noncollinear points x, y, z of the list.
diam-nc : HalfMono → ∀ b bs {x y z p q} → x ∈ (b ∷ bs) → y ∈ (b ∷ bs) → z ∈ (b ∷ bs) →
  ¬ (orient x y z ≡ 0ℚ) → p ∈ (b ∷ bs) → q ∈ (b ∷ bs) → ℓ (diff q p) ≤ wL (b ∷ bs)
diam-nc half b bs {x} {y} {z} {p} {q} mx my mz nxyz mp mq = go (orient p q x Q.≟ 0ℚ) (orient p q y Q.≟ 0ℚ) (orient p q z Q.≟ 0ℚ)
  where
  go : Dec (orient p q x ≡ 0ℚ) → Dec (orient p q y ≡ 0ℚ) → Dec (orient p q z ≡ 0ℚ) → ℓ (diff q p) ≤ wL (b ∷ bs)
  go (no n) _ _ = via half b bs mp mq mx n
  go (yes _) (no n) _ = via half b bs mp mq my n
  go (yes _) (yes _) (no n) = via half b bs mp mq mz n
  go (yes ox) (yes oy) (yes oz) = same (p ≟P q)
    where
    same : Dec (p ≡ q) → ℓ (diff q p) ≤ wL (b ∷ bs)
    same (no ne) = ⊥-elim (nxyz (line3 {p} {q} {x} {y} {z} ne ox oy oz))
    same (yes refl) = subst (_≤ wL (b ∷ bs)) (sym (ℓ-zero p))
      (≤-trans (LengthLaws.len-nonneg L (isℓ (diff y x))) (via half b bs mx my mz nxyz))

diam-dec : HalfMono → ∀ b bs {p q} → Dec (NonCollinear (Zs b bs)) → p ∈ (b ∷ bs) → q ∈ (b ∷ bs) → ℓ (diff q p) ≤ wL (b ∷ bs)
diam-dec half b bs (yes (x , y , z , mx , my , mz , n)) mp mq =
  diam-nc half b bs (hullPolygon-vertices b bs mx) (hullPolygon-vertices b bs my) (hullPolygon-vertices b bs mz) n mp mq
diam-dec half b bs {p} {q} (no ¬nc) mp mq =
  subst (ℓ (diff q p) ≤_) (sym (ColData.width cd)) (seg-le {ColData.p cd} {ColData.q cd} {p} {q} (ColData.on cd mp) (ColData.on cd mq))
  where cd = col-data b bs ¬nc

diameter : HalfMono → ∀ {B p q} → p ∈ B → q ∈ B → ℓ (diff q p) ≤ wL B
diameter half {[]} ()
diameter half {b ∷ bs} mp mq = diam-dec half b bs (nc? (Zs b bs)) mp mq

-- Theorem.
segment : HalfMono → Segment
segment half = record { width-segment = width-segment ; diameter = diameter half }

-- Theorem. Adding a point does not decrease the half-perimeter of the hull.
addPoint-total : HalfMono → AddPoint
addPoint-total half = WAP.addPoint G L S D H ℓ isℓ half (segment half)
