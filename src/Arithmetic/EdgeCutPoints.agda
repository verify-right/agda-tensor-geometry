{-# OPTIONS --safe --without-K #-}
-- The edge cuts of Arithmetic.EdgeCutChain for lists of points over a finite universe, and the
-- comparison e(S) ≤ e(S′) of Lemma A.10.
--
-- Eto, The Integers We Thought We Knew, Lemma A.10 with Lemmas A.8, A.9:
-- https://hexagonmath.org/pdf/2612.04265v1#page=45
--
-- Setting. pts : Vec Point N lists distinct points (`inj`). A list Z of points of the universe
-- has the mask `maskOf pts Z` (Arithmetic.PointUniverse), and
--   eL Z = e (maskOf pts Z),   e X = w X − δ X   (Arithmetic.CutTreeValidG, w = WidthMask.wMask)
-- is the excess of a list. `Ok Z = Covers pts Z`: every point of Z is in the universe.
-- Arithmetic.MaskListBridge identifies the two excesses: eL (members pts X) ≡ e X for a mask X
-- (maskOf-members) and eL is constant on lists with the same members (maskOf-≈).
--
-- Cut of Z along the line of an edge (p, q) of S, S ⊆ conv Z, when some point of Z lies
-- strictly beyond the line. With Crossings x₁, x₂ (the ends of conv Z ∩ line, a point cut
-- of Z′ = Z ++ [x₁, x₂] by `mk-cut`):
--   Z⁺ = open⁺ Z′ ++ E,   Z⁻ = open⁻ Z′ ++ E,   E = [x₁, x₂].
-- Proved here (all from existing lemmas):
--   side      conv Z⁺ ⊆ {0 ≤ orient p q}                 (Arithmetic.EdgeCutGeometry.side-⁺)
--   inside    conv Z⁺ ⊆ conv Z                           (inside-⁺)
--   split     eL Z⁺ + eL Z⁻ ≤ eL Z                       Lemma A.8: `split-list`, from
--                                                        NodeGeomWidth.node-of-width,
--                                                        CutTreeValidG.node-split, Y⁺-mask, and
--                                                        hull invariance eL Z′ ≡ eL Z
--   nonneg    0 ≤ eL Z⁻                                  Lemma A.9 (field A9)
--   a point of Z strictly inside                         Arithmetic.EdgeCutPositive
-- When no point of Z is strictly beyond the line, Z⁺ = Z and Z⁻ = [p]; eL [p] = 0 is
-- `point-zero-of` (WidthMask.wMask-flat for a = b, and δ of a point is 0).
--
-- Hypotheses. All remaining assumptions are the fields of the record `Hyp`:
--   hull-inv     eL A ≡ eL B for covered lists with conv A = conv B
--                (wMask-≈ʰ for w; for δ the hull invariance of CutTreeValidG.e-hull
--                 needs a price certificate, so it stays a hypothesis);
--   A9           0 ≤ eL Z for covered Z (Lemma A.9; `A9-from-trees` from a cut tree of Z with
--                Arithmetic.PointCutNode.Facts, by e-nonneg-root);
-- The crossings of the line with conv Z are no longer a hypothesis: `crossings-of-polygon`
-- (Arithmetic.EdgeCutCrossings) constructs them from p ≠ q in conv Z.
--   cover-E      the crossings are points of the universe;
--   geom         NodeGeomHyp of the cut `mk-cut` (price law, CutData of the closed sides;
--                Arithmetic.CutDataCrossings.cutData-of-crossings).
-- The theorem `a10-edge` states e(S) ≤ e(S′) for non-collinear S ⊆ conv S′ over the universe.
open import Data.Nat.Base using (ℕ)
module Arithmetic.EdgeCutPoints {N : ℕ} where

open import Arithmetic.ConvexSplit using (Point)
open import Arithmetic.CutMasks using (⊕; ⊖)
open import Arithmetic.CutTreeValidG {N} using (module OnTreesG)
open import Arithmetic.EdgeCutGeometry
open import Arithmetic.EdgeCutCrossings using (crossings-of-polygon)
open import Arithmetic.EdgeCutPositive using (positive-point)
import Arithmetic.EdgeCutChain as ECC
open import Arithmetic.Halving using (DistribOverSum)
open import Arithmetic.ConvexCalculus using (module Calc)
open import Arithmetic.ClipWidthCut using () renaming (sites to msites)
open import Arithmetic.HullHalfPlane using (hull-left)
open import Arithmetic.MaskListBridge using (maskOf-≈; maskOf-members)
open import Arithmetic.MaskMembers using (members; members-sites; sites-members)
open import Arithmetic.WalkTelescope using (QPlane)
open import Arithmetic.Zonogon using (∈L)
open import Arithmetic.ConvexSplit using (diff)
open import Arithmetic.Intersecting {N} using (module Prices)
open import Arithmetic.LengthHomogeneity using (Homogeneous)
open import Arithmetic.LengthLaws using (LengthLaws)
import Arithmetic.NodeGeomWidth {N} as NGW
open import Arithmetic.Orientation using (orient; orient-same₁)
open import Arithmetic.OrderedGroup using (OrderedAbelianGroup; Scaling)
open import Arithmetic.PlanarEdgeSeparation using (NonCollinear)
open import Arithmetic.PlanarHull using (InHull; hull-point)
open import Arithmetic.PlanarHullEdges using (Supports)
open import Arithmetic.PointCutFlatten using (Covers; mask-cut; Y⁺-mask; Y⁻-mask)
open import Arithmetic.PointCutNode {N} using (module Geom)
open import Arithmetic.PointCutTree using (PCut; PTree; sites; Y⁺; Y⁻; open⁺; open⁻; part)
open import Arithmetic.PointUniverse using (maskOf)
import Arithmetic.WidthMask as WM
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Fin.Base using (Fin)
open import Data.Fin.Subset using (Subset; ⁅_⁆; Nonempty; _⊆_) renaming (_∈_ to _∈ˢ_)
open import Data.Fin.Subset.Properties using (x∈⁅x⁆; x∈⁅y⁆⇒x≡y)
open import Data.List.Base using (List; []; _∷_; _++_)
open import Data.List.Membership.Propositional using (_∈_; find)
open import Data.List.Membership.Propositional.Properties using (∈-++⁺ˡ; ∈-++⁺ʳ; ∈-++⁻)
open import Data.List.Relation.Unary.All using (All)
import Data.List.Relation.Unary.All as All
open import Data.List.Relation.Unary.All.Properties using (¬Any⇒All¬)
open import Data.List.Relation.Unary.Any using (Any; any?; here; there)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂; ∃)
open import Data.Rational.Base using (ℚ; 0ℚ; _<_) renaming (_≤_ to _≤ℚ_)
import Data.Rational.Properties as Q
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Vec.Base using (Vec; lookup)
open import Level using () renaming (zero to lzero)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst)
open import Relation.Nullary.Decidable using (Dec; yes; no)

open Calc QPlane using (conv-mono)

private
  Mask = Subset N
  Site = Fin N

module Over (G : OrderedAbelianGroup lzero lzero) (L : LengthLaws G) (S : Scaling G)
  (D : DistribOverSum G S) (H : Homogeneous G L S)
  (ℓ : Point → OrderedAbelianGroup.Carrier G) (isℓ : ∀ e → LengthLaws.IsLen L e (ℓ e))
  (total : ∀ v → ∃ λ a → LengthLaws.IsLen L v a)
  (let open OrderedAbelianGroup G renaming (Carrier to V))
  (δ : Mask → V)
  (sub : Prices.Intersecting commutativeMonoid _≤_ ≤-reflexive ≤-trans +-mono-≤ δ)
  (point : ∀ p → δ ⁅ p ⁆ ≡ 0#)
  (grows : ∀ {A B} → Nonempty A → A ⊆ B → δ A ≤ δ B)
  (cancel : Prices.Cancel commutativeMonoid _≤_ ≤-reflexive ≤-trans +-mono-≤ δ)
  (pts : Vec Point N)
  (inj : ∀ i j → lookup pts i ≡ lookup pts j → i ≡ j) where

  private
    module NG = NGW.Over G L S D H ℓ isℓ total δ sub point grows cancel pts
    module Gm = Geom G δ sub point grows cancel (WM.wMask (lookup pts) G L S D H ℓ isℓ)
    module EC = ECC G

  e : Mask → V
  e = Gm.T.O.St.e

  -- The excess of a list of points of the universe.
  eL : List Point → V
  eL Z = e (maskOf pts Z)

  Ok : List Point → Set
  Ok = Covers pts

  ------------------------------------------------------------------
  -- The excess of a point of the universe is 0.

  private
    w = WM.wMask (lookup pts) G L S D H ℓ isℓ

    -- The mask of the list [pts i] is the singleton of the site i.
    mask-point : ∀ i → maskOf pts (lookup pts i ∷ []) ≡ ⁅ i ⁆
    mask-point i = trans (maskOf-≈ pts fwd bwd) (maskOf-members pts inj ⁅ i ⁆)
      where
      fwd : ∀ {x} → x ∈ (lookup pts i ∷ []) → x ∈ members (lookup pts) ⁅ i ⁆
      fwd (here refl) = sites-members (lookup pts) ⁅ i ⁆ (i , x∈⁅x⁆ i , refl)
      bwd : ∀ {x} → x ∈ members (lookup pts) ⁅ i ⁆ → x ∈ (lookup pts i ∷ [])
      bwd m = back (members-sites (lookup pts) ⁅ i ⁆ m)
        where back : ∀ {x} → (∃ λ j → j ∈ˢ ⁅ i ⁆ × lookup pts j ≡ x) → x ∈ (lookup pts i ∷ [])
              back (j , j∈ , refl) = here (cong (lookup pts) (x∈⁅y⁆⇒x≡y i j∈))

    -- A single site has width 0 (the segment [a, a]).
    width-point : ∀ i → w ⁅ i ⁆ ≡ 0#
    width-point i = WM.wMask-flat (lookup pts) G L S D H ℓ isℓ (i , x∈⁅x⁆ i) a a f g len
      where
      a = lookup pts i
      f : ∀ {x} → Calc.Conv QPlane (msites (lookup pts) ⁅ i ⁆) x → Calc.Conv QPlane (∈L (a ∷ a ∷ [])) x
      f = conv-mono (λ { (j , j∈ , refl) → here (cong (lookup pts) (x∈⁅y⁆⇒x≡y i j∈)) })
      g : ∀ {x} → Calc.Conv QPlane (∈L (a ∷ a ∷ [])) x → Calc.Conv QPlane (msites (lookup pts) ⁅ i ⁆) x
      g = conv-mono (λ { (here refl) → i , x∈⁅x⁆ i , refl ; (there (here refl)) → i , x∈⁅x⁆ i , refl })
      len : LengthLaws.IsLen L (diff a a) 0#
      len = subst (λ v → LengthLaws.IsLen L v 0#) (sym (diff-self a)) (LengthLaws.len-zero L)
        where diff-self : ∀ a → diff a a ≡ (0ℚ , 0ℚ)
              diff-self (a₁ , a₂) = cong₂ _,_ (Q.+-inverseʳ a₁) (Q.+-inverseʳ a₂)

  -- e [x] = 0 for a point x of the universe.
  point-zero-of : ∀ {x} → Ok (x ∷ []) → eL (x ∷ []) ≡ 0#
  point-zero-of {x} cov = go (cov (here refl))
    where
    go : (∃ λ i → lookup pts i ≡ x) → eL (x ∷ []) ≡ 0#
    go (i , refl) = trans (cong e (mask-point i))
      (trans (cong₂ _-_ (width-point i) (point i)) (+-inverseʳ 0#))

  _⊑_ : List Point → List Point → Set
  _⊑_ = EC._⊑_ eL Ok

  -- Lemma A.8 for lists: the split of the point cut `c` of Z.
  split-list : ∀ {Z} (c : PCut Z) (cov : Covers pts Z) (x₁ x₂ : Point) (eq : PCut.E c ≡ x₁ ∷ x₂ ∷ [])
    (covE : Covers pts (PCut.E c)) →
    NG.NodeGeomHyp c (proj₁ (covE (subst (x₁ ∈_) (sym eq) (here refl))))
                     (proj₁ (covE (subst (x₂ ∈_) (sym eq) (there (here refl))))) →
    eL (Y⁺ c) + eL (Y⁻ c) ≤ eL Z
  split-list c cov x₁ x₂ eq covE h = ≤-trans
    (≤-reflexive (cong₂ _+_ (cong e (sym (Y⁺-mask pts inj c cov))) (cong e (sym (Y⁻-mask pts inj c cov)))))
    (Gm.T.node-split (mask-cut pts inj c cov) (NG.node-of-width inj c cov x₁ x₂ eq covE h))

  -- Lemma A.9 for lists: it holds when every covered list has a cut tree with its node facts.
  A9-from-trees : (∀ {Z} → Ok Z → Σ (PTree Z) λ t → Σ (Covers pts (sites t)) λ cov → Gm.Facts pts inj t cov) →
    ∀ {Z} → Ok Z → 0# ≤ eL Z
  A9-from-trees trees {Z} okZ = let t , cov , f = trees okZ in Gm.e-nonneg-root pts inj t cov f

  ------------------------------------------------------------------
  -- The hypotheses.

  tail-cov : ∀ {Z E : List Point} → Covers pts (Z ++ E) → Covers pts E
  tail-cov {Z} cz m = cz (∈-++⁺ʳ Z m)

  record Hyp : Set where
    field
      hull-inv : EC.HullInvariant eL Ok
      A9 : ∀ {Z} → Ok Z → 0# ≤ eL Z
      cover-E : ∀ (p q : Point) {Z a b} (okZ : Ok Z) (a∈ : a ∈ Z) (a⁺ : 0ℚ < orient p q a)
        (b∈ : b ∈ Z) (b⁻ : orient p q b < 0ℚ) (ip : InHull Z p) (iq : InHull Z q) (p≢q : p ≡ q → ⊥) →
        Ok (Z ++ Crossings.E (crossings-of-polygon p q Z a∈ a⁺ b∈ b⁻ ip iq p≢q))
      geom : ∀ (p q : Point) {Z a b} (okZ : Ok Z) (a∈ : a ∈ Z) (a⁺ : 0ℚ < orient p q a)
        (b∈ : b ∈ Z) (b⁻ : orient p q b < 0ℚ) (ip : InHull Z p) (iq : InHull Z q) (p≢q : p ≡ q → ⊥) →
        NG.NodeGeomHyp (mk-cut (crossings-of-polygon p q Z a∈ a⁺ b∈ b⁻ ip iq p≢q) a∈ a⁺ b∈ b⁻)
          (proj₁ (tail-cov (cover-E p q okZ a∈ a⁺ b∈ b⁻ ip iq p≢q) (here refl)))
          (proj₁ (tail-cov (cover-E p q okZ a∈ a⁺ b∈ b⁻ ip iq p≢q) (there (here refl))))

  ------------------------------------------------------------------
  -- The edge cut.

  private
    cov-part : ∀ s (sg : Point → _) {Z} → Ok Z → Ok (part s sg Z)
    cov-part s sg cz m = cz (proj₁ (part-sound s sg _ m))

  module _ (h : Hyp) where
    open Hyp h

    -- No point of Z beyond the line: the cut is trivial (Z⁺ = Z, Z⁻ = [p]).
    vacuous : ∀ {S Z p q} → Ok S → Ok Z → p ∈ S → (∀ {z} → z ∈ Z → 0ℚ ≤ℚ orient p q z) →
      S ⊑ Z → EC.EdgeCut eL Ok S Z p q
    vacuous {S} {Z} {p} {q} okS okZ p∈ allnn SZ = record
      { Z⁺ = Z
      ; Z⁻ = p ∷ []
      ; keeps = SZ
      ; inside = λ x → x
      ; side = hull-left p q allnn
      ; split = ≤-trans (≤-reflexive (cong (eL Z +_) pz)) (≤-reflexive (+-identityʳ (eL Z)))
      ; nonneg = ≤-reflexive (sym pz)
      ; ok⁺ = okZ
      }
      where
      pz : eL (p ∷ []) ≡ 0#
      pz = point-zero-of (λ { (here refl) → okS p∈ })

    -- Some point b of Z strictly beyond the line.
    cutting : ∀ {S Z p q b} → NonCollinear S → Ok Z → p ∈ S → q ∈ S → Supports S p q → S ⊑ Z →
      b ∈ Z → orient p q b < 0ℚ → EC.EdgeCut eL Ok S Z p q
    cutting {S} {Z} {p} {q} {b} nc okZ p∈S q∈S sup SZ b∈ b⁻ = decide (any? (λ z → 0ℚ Q.<? orient p q z) Z)
      where
      p≢q : p ≡ q → ⊥
      p≢q refl = Q.<-irrefl (orient-same₁ p b) b⁻

      decide : Dec (Any (λ z → 0ℚ < orient p q z) Z) → EC.EdgeCut eL Ok S Z p q
      decide (no ¬pos) = ⊥-elim (positive-point nc sup p≢q (λ m → SZ (hull-point m))
        (λ {z} m → Q.≮⇒≥ (All.lookup (¬Any⇒All¬ Z ¬pos) m)))
      decide (yes pos) = go (find pos)
        where
        go : (∃ λ a → a ∈ Z × 0ℚ < orient p q a) → EC.EdgeCut eL Ok S Z p q
        go (a , a∈ , a⁺) = build
          where
          cr = crossings-of-polygon p q Z a∈ a⁺ b∈ b⁻ (SZ (hull-point p∈S)) (SZ (hull-point q∈S)) p≢q
          open Crossings cr using (x₁; x₂; on₁; on₂; in₁; in₂; half) renaming (E to E′)
          c = mk-cut cr a∈ a⁺ b∈ b⁻
          cE : Ok (Z ++ E′)
          cE = cover-E p q okZ a∈ a⁺ b∈ b⁻ (SZ (hull-point p∈S)) (SZ (hull-point q∈S)) p≢q
          sideE : ∀ {y} → y ∈ E′ → 0ℚ ≤ℚ orient p q y
          sideE (here refl) = Q.≤-reflexive (sym on₁)
          sideE (there (here refl)) = Q.≤-reflexive (sym on₂)
          hullE : ∀ {y} → y ∈ E′ → InHull Z y
          hullE (here refl) = in₁
          hullE (there (here refl)) = in₂
          hullL : ∀ {y} → y ∈ (Z ++ E′) → InHull Z y
          hullL {y} m = from (∈-++⁻ Z m)
            where from : y ∈ Z ⊎ y ∈ E′ → InHull Z y
                  from (inj₁ z) = hull-point z
                  from (inj₂ e′) = hullE e′
          Z′⊑Z : (Z ++ E′) ⊑ Z
          Z′⊑Z = hull-trans hullL
          Z⊑Z′ : Z ⊑ (Z ++ E′)
          Z⊑Z′ = hull-sub ∈-++⁺ˡ
          eq : eL (Z ++ E′) ≡ eL Z
          eq = hull-inv cE okZ Z′⊑Z Z⊑Z′
          covY : ∀ s → Ok (part s (edgeSign p q) (Z ++ E′) ++ E′)
          covY s {x} m = from (∈-++⁻ (part s (edgeSign p q) (Z ++ E′)) m)
            where from : x ∈ part s (edgeSign p q) (Z ++ E′) ⊎ x ∈ E′ → ∃ λ i → lookup pts i ≡ x
                  from (inj₁ o) = cE (proj₁ (part-sound s (edgeSign p q) (Z ++ E′) o))
                  from (inj₂ e′) = cE (∈-++⁺ʳ Z e′)
          build : EC.EdgeCut eL Ok S Z p q
          build = record
            { Z⁺ = Y⁺ c
            ; Z⁻ = Y⁻ c
            ; keeps = λ {x} hx → half (hull-sub ∈-++⁺ˡ (SZ hx)) (hull-left p q sup hx)
            ; inside = Cut.inside-⁺ p q {Z} {Z ++ E′} {E′} hullL hullE
            ; side = Cut.side-⁺ p q {Z ++ E′} {E′} sideE
            ; split = ≤-trans (split-list c cE x₁ x₂ refl (tail-cov cE) (geom p q okZ a∈ a⁺ b∈ b⁻ (SZ (hull-point p∈S)) (SZ (hull-point q∈S)) p≢q)) (≤-reflexive eq)
            ; nonneg = A9 (covY ⊖)
            ; ok⁺ = covY ⊕
            }

    -- The cutter of a non-collinear S over the universe.
    edge-cutter : ∀ {S} → NonCollinear S → Ok S → EC.EdgeCutter eL Ok S
    edge-cutter {S} nc okS {Z} {p} {q} okZ p∈ q∈ sup SZ = dispatch (any? (λ z → orient p q z Q.<? 0ℚ) Z)
      where
      dispatch : Dec (Any (λ z → orient p q z < 0ℚ) Z) → EC.EdgeCut eL Ok S Z p q
      dispatch (yes neg) = go (find neg)
        where go : (∃ λ b → b ∈ Z × orient p q b < 0ℚ) → EC.EdgeCut eL Ok S Z p q
              go (b , b∈ , b⁻) = cutting nc okZ p∈ q∈ sup SZ b∈ b⁻
      dispatch (no ¬neg) = vacuous okS okZ p∈ (λ {z} m → Q.≮⇒≥ (All.lookup (¬Any⇒All¬ Z ¬neg) m)) SZ

    -- Lemma A.10: e(S) ≤ e(S′) for non-collinear S ⊆ conv S′ over the universe.
    a10-edge : ∀ {S S′} → NonCollinear S → Ok S → Ok S′ → S ⊑ S′ → eL S ≤ eL S′
    a10-edge nc okS okS′ sS = EC.edge-trace eL Ok nc (edge-cutter nc okS) hull-inv okS okS′ sS
