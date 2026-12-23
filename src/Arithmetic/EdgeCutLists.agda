{-# OPTIONS --safe --without-K #-}
-- The excess of a list of points, defined on all lists, and Lemma A.10 over lists.
--
-- Eto, The Integers We Thought We Knew, Lemmas A.6(a), A.8, A.9, A.10:
-- https://hexagonmath.org/pdf/2612.04265v1#page=45
--
-- The price is a function δL : List Point → V with the laws of Arithmetic.ListPrice
-- (hull invariance, δL [x] = 0, monotonicity, subadditivity). The excess of a list is
--   eL Z = wList Z − δL Z,
-- with wList the width of the hull polygon (Arithmetic.WidthMask.wList). eL depends on the
-- hull of Z only (`eL-hull`), so `HullInvariant` is a theorem, and eL [x] = 0.
--
-- Over a universe pts with distinct points (`OnUniverse`) the mask excess of
-- δ X = δL (members X) is eL on covered lists (`e-agree`). For a list W, `At W` takes the
-- deduplicated points of W as universe (Arithmetic.ListUniverse), so the mask results of
-- Arithmetic.PointCutNode apply to any point cut of W; the seam points are points of W:
--   At.split     eL (Y⁺ c) + eL (Y⁻ c) ≤ eL W      Lemma A.8, from At.GeomHyp
--   At.A9-tree   0 ≤ eL Z                            Lemma A.9, from the node facts of a cut tree of Z
--
-- Hypotheses of `a10-edge′` (record `Hyp`, besides the laws `ListPrice δL`):
--   A9    0 ≤ eL Z for nonempty Z;
--   geom  At.GeomHyp of the point cut mk-cut of Z ++ [x₁, x₂] (Arithmetic.EdgeCutGeometry), where
--         x₁, x₂ are the crossings of the line of (p, q) with conv Z
--         (Arithmetic.EdgeCutCrossings.crossings-of-polygon).
-- There is no universe condition: Ok = λ _ → ⊤.
open import Arithmetic.OrderedGroup using (OrderedAbelianGroup; Scaling)
open import Level using () renaming (zero to lzero)
module Arithmetic.EdgeCutLists where

open import Arithmetic.ConvexCalculus using (module Calc)
open import Arithmetic.ConvexSplit using (Point; diff)
open import Arithmetic.EdgeCutGeometry
open import Arithmetic.EdgeCutCrossings using (crossings-of-polygon)
open import Arithmetic.EdgeCutPositive using (positive-point)
import Arithmetic.EdgeCutChain as ECC
open import Arithmetic.HullHalfPlane using (hull-left)
open import Arithmetic.Orientation using (orient; orient-same₁)
open import Arithmetic.PlanarEdgeSeparation using (NonCollinear)
open import Arithmetic.PlanarHullEdges using (Supports)
open import Data.List.Membership.Propositional using (find)
open import Data.List.Membership.Propositional.Properties using (∈-++⁺ˡ)
open import Data.List.Relation.Unary.Any using (Any; any?)
open import Data.List.Relation.Unary.All.Properties using (¬Any⇒All¬)
import Data.List.Relation.Unary.All as All
open import Data.Rational.Base using (_<_) renaming (_≤_ to _≤ℚ_)
open import Data.Unit.Base using (⊤; tt)
open import Relation.Nullary.Decidable using (Dec; yes; no)
open import Arithmetic.PointCutTree using (open⁺; open⁻)
open import Arithmetic.PointCutTree using (∈-part)
open import Arithmetic.Halving using (DistribOverSum)
open import Arithmetic.LengthHomogeneity using (Homogeneous)
open import Arithmetic.LengthLaws using (LengthLaws)
import Arithmetic.ListPrice
import Arithmetic.ListUniverse as LU
open import Arithmetic.MaskListBridge using (members-maskOf)
open import Arithmetic.PlanarHull using (InHull; hull-point; hull-empty)
open import Arithmetic.PlanarSeparationInstance using (hull→conv; conv→hull)
open import Arithmetic.CutMasks using (⊕; ⊖)
open import Arithmetic.PointCutFlatten using (Covers; mask-cut; Y⁺-mask; Y⁻-mask)
open import Arithmetic.PointCutTree using (PCut; Y⁺; Y⁻; part; PTree; leaf; node; sites)
import Arithmetic.NodeGeomWidth as NGW
import Arithmetic.PointCutNode as PCN
open import Arithmetic.PointUniverse using (maskOf)
open import Arithmetic.WalkTelescope using (QPlane)
open import Arithmetic.Zonogon using (∈L)
import Arithmetic.WidthMask as WM
open import Arithmetic.MaskMembers using (members)
import Data.Vec.Base
open import Data.Vec.Base using (Vec)
open import Data.Nat.Base using (ℕ)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Fin.Base using (Fin; zero)
open import Data.Fin.Subset using (⁅_⁆)
open import Data.Fin.Subset.Properties using (x∈⁅x⁆)
open import Data.List.Base using (List; []; _∷_; _++_)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Membership.Propositional.Properties using (∈-++⁻; ∈-++⁺ʳ)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂; ∃)
open import Data.Rational.Base using (ℚ; 0ℚ)
import Data.Rational.Properties as Q
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst)

open Calc QPlane using (conv-mono)

module Over (G : OrderedAbelianGroup lzero lzero) (L : LengthLaws G) (S : Scaling G)
  (D : DistribOverSum G S) (H : Homogeneous G L S)
  (ℓ : Point → OrderedAbelianGroup.Carrier G) (isℓ : ∀ e → LengthLaws.IsLen L e (ℓ e))
  (total : ∀ v → ∃ λ a → LengthLaws.IsLen L v a)
  (let open OrderedAbelianGroup G renaming (Carrier to V))
  (δL : List Point → V) (P : Arithmetic.ListPrice.ListPrice G δL) where

  open Arithmetic.ListPrice.ListPrice P

  private module W0 = WM {0} (λ ())

  -- The width of the hull polygon of a list; independent of any universe.
  wL : List Point → V
  wL = W0.wList G L S D H ℓ isℓ

  -- The excess of a list.
  eL : List Point → V
  eL Z = wL Z - δL Z

  -- wL depends on the hull only.
  wL-hull : ∀ {A B} → (∀ {x} → InHull A x → InHull B x) → (∀ {x} → InHull B x → InHull A x) → wL A ≡ wL B
  wL-hull {[]} {[]} f g = refl
  wL-hull {[]} {y ∷ B} f g = ⊥-elim (hull-empty (g (hull-point (here refl))))
  wL-hull {x ∷ A} {[]} f g = ⊥-elim (hull-empty (f (hull-point (here refl))))
  wL-hull {x ∷ A} {y ∷ B} f g = W0.wList-cong G L S D H ℓ isℓ (λ c → hull→conv (f (conv→hull c))) (λ c → hull→conv (g (conv→hull c)))

  -- wL depends on the members only.
  wL-members : ∀ {A B} → (∀ {y} → y ∈ A → y ∈ B) → (∀ {y} → y ∈ B → y ∈ A) → wL A ≡ wL B
  wL-members {A} {B} f g = wL-hull (hull-sub f) (hull-sub g)

  -- Hence the excess does.
  eL-hull : ∀ {A B} → (∀ {x} → InHull A x → InHull B x) → (∀ {x} → InHull B x → InHull A x) → eL A ≡ eL B
  eL-hull f g = cong₂ _-_ (wL-hull f g) (hull-inv f g)

  -- The width is independent of the position function of the module WidthMask.
  wList-indep : ∀ {n} (Pos : Fin n → Point) (Z : List Point) → WM.wList Pos G L S D H ℓ isℓ Z ≡ wL Z
  wList-indep Pos [] = refl
  wList-indep Pos (x ∷ Z) = refl

  -- The excess of a single point is 0.
  wL-point : ∀ x → wL (x ∷ []) ≡ 0#
  wL-point x = WM1.wMask-flat G L S D H ℓ isℓ {⁅ zero ⁆} (zero , x∈⁅x⁆ zero) x x
    (conv-mono (λ { (j , j∈ , refl) → here refl })) (conv-mono (λ { (here refl) → zero , x∈⁅x⁆ zero , refl ; (there (here refl)) → zero , x∈⁅x⁆ zero , refl })) len
    where
    module WM1 = WM {1} (λ _ → x)
    len : LengthLaws.IsLen L (diff x x) 0#
    len = subst (λ v → LengthLaws.IsLen L v 0#) (sym (diff-self x)) (LengthLaws.len-zero L)
      where diff-self : ∀ a → diff a a ≡ (0ℚ , 0ℚ)
            diff-self (a₁ , a₂) = cong₂ _,_ (Q.+-inverseʳ a₁) (Q.+-inverseʳ a₂)

  eL-point : ∀ x → eL (x ∷ []) ≡ 0#
  eL-point x = trans (cong₂ _-_ (wL-point x) (point x)) (+-inverseʳ 0#)

  ------------------------------------------------------------------
  -- Over the universe of a list W.

  -- Over any universe with distinct points: the mask excess of the restriction
  -- δ X = δL (members X) is the list excess of the covered lists.
  module OnUniverse {N : ℕ} (pts : Vec Point N) (inj : ∀ i j → Data.Vec.Base.lookup pts i ≡ Data.Vec.Base.lookup pts j → i ≡ j) where
    module R = Arithmetic.ListPrice.Restrict G δL P pts inj
    module NG = NGW.Over {N} G L S D H ℓ isℓ total R.δ R.sub-δ R.point-δ R.grows-δ R.cancel-δ pts
    module Gm = PCN.Geom {N} G R.δ R.sub-δ R.point-δ R.grows-δ R.cancel-δ
      (WM.wMask (Data.Vec.Base.lookup pts) G L S D H ℓ isℓ)

    -- The mask excess of a covered list is its list excess.
    e-agree : ∀ Z → Covers pts Z → Gm.T.O.St.e (maskOf pts Z) ≡ eL Z
    e-agree Z cov = cong₂ _-_
      (trans (wList-indep (Data.Vec.Base.lookup pts) (members (Data.Vec.Base.lookup pts) (maskOf pts Z))) (wL-members {members (Data.Vec.Base.lookup pts) (maskOf pts Z)} {Z} fwd bwd))
      (members-inv {members (Data.Vec.Base.lookup pts) (maskOf pts Z)} {Z} fwd bwd)
      where
      fwd : ∀ {y} → y ∈ members (Data.Vec.Base.lookup pts) (maskOf pts Z) → y ∈ Z
      fwd {y} = proj₂ (members-maskOf pts cov {y})
      bwd : ∀ {y} → y ∈ Z → y ∈ members (Data.Vec.Base.lookup pts) (maskOf pts Z)
      bwd {y} = proj₁ (members-maskOf pts cov {y})

  module At (W : List Point) where
    open OnUniverse (LU.pts W) (LU.pts-inj W) public
    N = LU.size W
    pts = LU.pts W
    inj = LU.pts-inj W

    -- The site of a point of W.
    site : ∀ {x} → x ∈ W → Fin N
    site m = proj₁ (LU.covers W m)

    -- The hypothesis of Lemma A.8 for the point cut c of W with seam E = [x₁, x₂]:
    -- NodeGeomHyp (Arithmetic.NodeGeomWidth) of c at the sites of x₁ and x₂ in the universe of W.
    GeomHyp : (c : PCut W) (x₁ x₂ : Point) → PCut.E c ≡ x₁ ∷ x₂ ∷ [] → (∀ {x} → x ∈ PCut.E c → x ∈ W) → Set
    GeomHyp c x₁ x₂ eq E⊆W = NG.NodeGeomHyp c
      (site (E⊆W (subst (x₁ ∈_) (sym eq) (here refl))))
      (site (E⊆W (subst (x₂ ∈_) (sym eq) (there (here refl)))))

    -- Lemma A.9 for the root Z of a cut tree t whose sites are in the universe of W:
    -- 0 ≤ eL Z from the node facts of t (Arithmetic.PointCutNode.Geom.Facts).
    A9-tree : ∀ {Z} (t : PTree Z) (cov : Covers pts (sites t)) → Gm.Facts pts inj t cov → 0# ≤ eL Z
    A9-tree {Z} t cov f = subst (0# ≤_) (e-agree Z (λ m → cov (Z⊆sites t m))) (Gm.e-nonneg-root pts inj t cov f)
      where
      Z⊆sites : ∀ {Z} (t : PTree Z) {x} → x ∈ Z → x ∈ sites t
      Z⊆sites (leaf _) m = m
      Z⊆sites (node _ _ _) m = ∈-++⁺ˡ m

    private
      cov-Y : ∀ (c : PCut W) (E⊆W : ∀ {x} → x ∈ PCut.E c → x ∈ W) (s : _) → Covers pts (part s (PCut.sg c) W ++ PCut.E c)
      cov-Y c E⊆W s {x} m = go (∈-++⁻ (part s (PCut.sg c) W) m)
        where
        go : x ∈ part s (PCut.sg c) W ⊎ x ∈ PCut.E c → ∃ λ i → Data.Vec.Base.lookup pts i ≡ x
        go (inj₁ o) = LU.covers W (proj₁ (part-sound s (PCut.sg c) W o))
        go (inj₂ e′) = LU.covers W (E⊆W e′)

    -- Lemma A.8 for lists: the split of the point cut c of W.
    split : (c : PCut W) (x₁ x₂ : Point) (eq : PCut.E c ≡ x₁ ∷ x₂ ∷ []) (E⊆W : ∀ {x} → x ∈ PCut.E c → x ∈ W) →
      GeomHyp c x₁ x₂ eq E⊆W → eL (Y⁺ c) + eL (Y⁻ c) ≤ eL W
    split c x₁ x₂ eq E⊆W h = ≤-trans
      (≤-reflexive (cong₂ _+_
        (trans (sym (e-agree (Y⁺ c) (cov-Y c E⊆W ⊕))) (cong Gm.T.O.St.e (sym (Y⁺-mask pts inj c (LU.covers W)))))
        (trans (sym (e-agree (Y⁻ c) (cov-Y c E⊆W ⊖))) (cong Gm.T.O.St.e (sym (Y⁻-mask pts inj c (LU.covers W)))))))
      (≤-trans (Gm.T.node-split (mask-cut pts inj c (LU.covers W))
        (NG.node-of-width inj c (LU.covers W) x₁ x₂ eq (λ m → LU.covers W (E⊆W m)) h))
        (≤-reflexive (e-agree W (LU.covers W))))

  ------------------------------------------------------------------
  -- The edge cut over all lists.

  private
    module EC = ECC G
    Ok : List Point → Set
    Ok _ = ⊤

  _⊑_ : List Point → List Point → Set
  _⊑_ = EC._⊑_ eL Ok

  -- The hypotheses of Lemma A.10 for lists.
  --   A9    Lemma A.9: 0 ≤ eL Z for a nonempty list Z;
  --   geom  NodeGeomHyp of the cut `mk-cut` of Z′ = Z ++ [x₁, x₂] (the sites of the
  --         deduplicated universe of Z′), for the crossings x₁, x₂ of the line of (p, q)
  --         with conv Z (Arithmetic.EdgeCutCrossings.crossings-of-polygon).
  record Hyp : Set where
    field
      A9 : ∀ {Z x} → x ∈ Z → 0# ≤ eL Z
      geom : ∀ (p q : Point) {Z a b} (a∈ : a ∈ Z) (a⁺ : 0ℚ < orient p q a)
        (b∈ : b ∈ Z) (b⁻ : orient p q b < 0ℚ) (ip : InHull Z p) (iq : InHull Z q) (p≢q : p ≡ q → ⊥) →
        let cr = crossings-of-polygon p q Z a∈ a⁺ b∈ b⁻ ip iq p≢q in
        At.GeomHyp (Z ++ Crossings.E cr) (mk-cut cr a∈ a⁺ b∈ b⁻) (Crossings.x₁ cr) (Crossings.x₂ cr) refl
          (λ {x} m → ∈-++⁺ʳ Z m)

  eL-hull-invariant : EC.HullInvariant eL Ok
  eL-hull-invariant _ _ = eL-hull

  module _ (h : Hyp) where
    open Hyp h

    -- No point of Z beyond the line: the cut is trivial (Z⁺ = Z, Z⁻ = [p]).
    vacuous : ∀ {S Z p q} → (∀ {z} → z ∈ Z → 0ℚ ≤ℚ orient p q z) → S ⊑ Z → EC.EdgeCut eL Ok S Z p q
    vacuous {S} {Z} {p} {q} allnn SZ = record
      { Z⁺ = Z
      ; Z⁻ = p ∷ []
      ; keeps = SZ
      ; inside = λ x → x
      ; side = hull-left p q allnn
      ; split = ≤-trans (≤-reflexive (cong (eL Z +_) (eL-point p))) (≤-reflexive (+-identityʳ (eL Z)))
      ; nonneg = ≤-reflexive (sym (eL-point p))
      ; ok⁺ = tt
      }

    -- Some point b of Z strictly beyond the line.
    cutting : ∀ {S Z p q b} → NonCollinear S → p ∈ S → q ∈ S → Supports S p q → S ⊑ Z →
      b ∈ Z → orient p q b < 0ℚ → EC.EdgeCut eL Ok S Z p q
    cutting {S} {Z} {p} {q} {b} nc p∈S q∈S sup SZ b∈ b⁻ = decide (any? (λ z → 0ℚ Q.<? orient p q z) Z)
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
          ip = SZ (hull-point p∈S)
          iq = SZ (hull-point q∈S)
          cr = crossings-of-polygon p q Z a∈ a⁺ b∈ b⁻ ip iq p≢q
          open Crossings cr using (x₁; x₂; on₁; on₂; in₁; in₂; half) renaming (E to E′)
          c = mk-cut cr a∈ a⁺ b∈ b⁻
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
          eq : eL (Z ++ E′) ≡ eL Z
          eq = eL-hull (hull-trans hullL) (hull-sub ∈-++⁺ˡ)
          build : EC.EdgeCut eL Ok S Z p q
          build = record
            { Z⁺ = Y⁺ c
            ; Z⁻ = Y⁻ c
            ; keeps = λ {x} hx → half (hull-sub ∈-++⁺ˡ (SZ hx)) (hull-left p q sup hx)
            ; inside = Cut.inside-⁺ p q {Z} {Z ++ E′} {E′} hullL hullE
            ; side = Cut.side-⁺ p q {Z ++ E′} {E′} sideE
            ; split = ≤-trans (At.split (Z ++ E′) c x₁ x₂ refl (λ {x} m → ∈-++⁺ʳ Z m)
                (geom p q a∈ a⁺ b∈ b⁻ ip iq p≢q)) (≤-reflexive eq)
            ; nonneg = A9 (∈-++⁺ˡ (∈-part (PCut.b∈ c) (PCut.b⁻ c)))
            ; ok⁺ = tt
            }

    -- The cutter of a non-collinear S.
    edge-cutter : ∀ {S} → NonCollinear S → EC.EdgeCutter eL Ok S
    edge-cutter {S} nc {Z} {p} {q} _ p∈ q∈ sup SZ = dispatch (any? (λ z → orient p q z Q.<? 0ℚ) Z)
      where
      dispatch : Dec (Any (λ z → orient p q z < 0ℚ) Z) → EC.EdgeCut eL Ok S Z p q
      dispatch (yes neg) = go (find neg)
        where go : (∃ λ b → b ∈ Z × orient p q b < 0ℚ) → EC.EdgeCut eL Ok S Z p q
              go (b , b∈ , b⁻) = cutting nc p∈ q∈ sup SZ b∈ b⁻
      dispatch (no ¬neg) = vacuous (λ {z} m → Q.≮⇒≥ (All.lookup (¬Any⇒All¬ Z ¬neg) m)) SZ

    -- Lemma A.10 for all lists: e(S) ≤ e(S′) for non-collinear S ⊆ conv S′.
    a10-edge′ : ∀ {S S′} → NonCollinear S → S ⊑ S′ → eL S ≤ eL S′
    a10-edge′ nc sS = EC.edge-trace eL Ok nc (edge-cutter nc) eL-hull-invariant tt tt sS
