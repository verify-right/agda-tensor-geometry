{-# OPTIONS --safe --without-K #-}
-- Node facts of the A.9 cut tree over lists of rational points.
--
-- Eto, The Integers We Thought We Knew, Lemma A.9:
-- https://hexagonmath.org/pdf/2612.04265v1#page=45
-- A point cut whose seam list is E = [x₁, x₂] (the two crossings of the
-- cutting line with the hull, stored as sites) flattens, through
-- Arithmetic.PointCutFlatten, to a mask cut with C = E. Then these fields of
-- Arithmetic.CutTreeValidG.Node are proved from the combinatorics of the cut:
--   C        = maskOf pts E
--   ne       Z has the site of p
--   p, q     the sites of x₁, x₂, with pk, qk (E ⊆ meet)
--   E⊆K      E = C ⊆ meet ss Z C
--   ne⁺, ne⁻ the open sides contain the points a, b of the point cut.
-- The fields that remain are geometric and are collected in `NodeGeom`:
--   cert, line, widths, hull-w, flat-w   the fields of FiniteHullBound.CutWitness
--                                        (Arithmetic.ClipWidthWitnessNE.planar-witness-cut-seam-NE),
--   hull⁺, hull⁻, w⁺, w⁻                 every site of a closed side lies in the hull
--                                        of Y±, and the widths agree.
-- `valid-flat` turns a tree of such facts, with nonnegative leaves, into a
-- valid flattened tree; `e-nonneg-root` is e(Z) = w(Z) − δ(Z) ≥ 0.
open import Data.Nat.Base using (ℕ)
module Arithmetic.PointCutNode {N : ℕ} where

open import Arithmetic.ConvexSplit using (Point)
open import Arithmetic.CutMasks using (closedSide⁺; closedSide⁻; meet)
import Arithmetic.CutTree {N} as CT
open import Arithmetic.CutTreeMeasure using () renaming (Y⁺ to Y⁺ᵐ; Y⁻ to Y⁻ᵐ)
open import Arithmetic.CutTreeValidG {N} using (module OnTreesG)
open import Arithmetic.Intersecting {N} using (module Prices)
open import Arithmetic.OrderedGroup using (OrderedAbelianGroup)
open import Arithmetic.PointCutFlatten
open import Arithmetic.PointCutTree
open import Arithmetic.PointUniverse
open import Data.Fin.Base using (Fin)
open import Data.Fin.Subset using (Subset; ⁅_⁆; _∈_; _∪_; Nonempty; _⊆_)
open import Data.Fin.Subset.Properties using (x∈p∪q⁺; x∈p∩q⁺)
open import Data.List.Base using (List; []; _∷_; _++_)
open import Data.List.Membership.Propositional using () renaming (_∈_ to _∈ˡ_)
open import Data.List.Membership.Propositional.Properties using (∈-++⁺ˡ; ∈-++⁺ʳ)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (inj₂)
open import Data.Vec.Base using (Vec; lookup)
import Data.Vec.Base as Vec
import Data.Vec.Properties as V
open import Level using () renaming (zero to lzero)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; trans; sym; subst)

private
  Mask = Subset N
  Site = Fin N

-- Members of the first list are sites of the tree.
head⊆sites : ∀ {Z} (t : PTree Z) {x} → x ∈ˡ Z → x ∈ˡ sites t
head⊆sites (leaf _) m = m
head⊆sites (node _ _ _) m = ∈-++⁺ˡ m

module Geom (G : OrderedAbelianGroup lzero lzero)
  (let open OrderedAbelianGroup G renaming (Carrier to V))
  (δ : Mask → V)
  (sub : Prices.Intersecting commutativeMonoid _≤_ ≤-reflexive ≤-trans +-mono-≤ δ)
  (point : ∀ p → δ ⁅ p ⁆ ≡ 0#)
  (grows : ∀ {A B} → Nonempty A → A ⊆ B → δ A ≤ δ B)
  (cancel : Prices.Cancel commutativeMonoid _≤_ ≤-reflexive ≤-trans +-mono-≤ δ)
  (w : Mask → V) where

  module T = OnTreesG G δ sub point grows cancel w
  open T using (Node; Valid; vleaf; vnode; nonneg)
  open T.O.St using (e; Hull; Between; d)

  -- The geometric facts of one node, for the cut with seam mask C = maskOf pts E
  -- and chord endpoints p, q.
  record NodeGeom {Z : List Point} (pts : Vec Point N) (c : PCut Z) (p q : Site) : Set where
    private
      Zm = maskOf pts Z
      C = maskOf pts (PCut.E c)
      ss = Vec.map (PCut.sg c) pts
    field
      cert : ∀ {z} → z ∈ C → Hull Zm z
      line : ∀ {z} → z ∈ meet ss Zm C → Between p z q
      widths : w (closedSide⁺ ss Zm C) + w (closedSide⁻ ss Zm C) ≡ w (Zm ∪ C) + w (meet ss Zm C)
      hull-w : w (Zm ∪ C) ≡ w Zm
      flat-w : w (meet ss Zm C) ≡ d p q
      hull⁺ : ∀ {z} → z ∈ closedSide⁺ ss Zm C → Hull (Y⁺ᵐ ss Zm C) z
      hull⁻ : ∀ {z} → z ∈ closedSide⁻ ss Zm C → Hull (Y⁻ᵐ ss Zm C) z
      w⁺ : w (closedSide⁺ ss Zm C) ≡ w (Y⁺ᵐ ss Zm C)
      w⁻ : w (closedSide⁻ ss Zm C) ≡ w (Y⁻ᵐ ss Zm C)

  module _ (pts : Vec Point N) (inj : ∀ i j → lookup pts i ≡ lookup pts j → i ≡ j) where

    inside-at : ∀ {L x} (j : Site) → lookup pts j ≡ x → x ∈ˡ L → j ∈ maskOf pts L
    inside-at {L} j refl m = V.lookup⇒[]= j (maskOf pts L) (trans (lookup-maskOf pts L j) (memSide-complete m))

    -- The mask of Z and the open sides of a point cut are nonempty.
    ne-Z : ∀ {Z} (c : PCut Z) (cov : Covers pts Z) → Nonempty (maskOf pts Z)
    ne-Z c cov = proj₁ (cov (PCut.p∈ c)) , inside-at (proj₁ (cov (PCut.p∈ c))) (proj₂ (cov (PCut.p∈ c))) (PCut.p∈ c)

    ne⁺-of : ∀ {Z} (c : PCut Z) (cov : Covers pts Z) →
      Nonempty (Y⁺ᵐ (Vec.map (PCut.sg c) pts) (maskOf pts Z) (maskOf pts (PCut.E c)))
    ne⁺-of c cov = subst Nonempty (sym (Y⁺-mask pts inj c cov))
      (proj₁ (cov (PCut.a∈ c)) , inside-at (proj₁ (cov (PCut.a∈ c))) (proj₂ (cov (PCut.a∈ c)))
        (∈-++⁺ˡ (∈-part (PCut.a∈ c) (PCut.a⁺ c))))

    ne⁻-of : ∀ {Z} (c : PCut Z) (cov : Covers pts Z) →
      Nonempty (Y⁻ᵐ (Vec.map (PCut.sg c) pts) (maskOf pts Z) (maskOf pts (PCut.E c)))
    ne⁻-of c cov = subst Nonempty (sym (Y⁻-mask pts inj c cov))
      (proj₁ (cov (PCut.b∈ c)) , inside-at (proj₁ (cov (PCut.b∈ c))) (proj₂ (cov (PCut.b∈ c)))
        (∈-++⁺ˡ (∈-part (PCut.b∈ c) (PCut.b⁻ c))))

    -- The node of the mask cut from the combinatorics of the point cut and NodeGeom.
    node-of : ∀ {Z} (c : PCut Z) (cov : Covers pts Z) (x₁ x₂ : Point) (eq : PCut.E c ≡ x₁ ∷ x₂ ∷ [])
      (covE : Covers pts (PCut.E c)) →
      NodeGeom pts c (proj₁ (covE (subst (x₁ ∈ˡ_) (sym eq) (here refl))))
                     (proj₁ (covE (subst (x₂ ∈ˡ_) (sym eq) (there (here refl))))) →
      Node (mask-cut pts inj c cov)
    node-of {Z} c cov x₁ x₂ eq covE g = record
      { C = C ; ne = ne ; cert = cert ; p = p ; q = q ; pk = C⊆meet pm ; qk = C⊆meet qm
      ; line = line ; widths = widths ; hull-w = hull-w ; flat-w = flat-w
      ; E⊆K = C⊆meet ; ne⁺ = ne⁺ ; ne⁻ = ne⁻ ; hull⁺ = hull⁺ ; hull⁻ = hull⁻ ; w⁺ = w⁺ ; w⁻ = w⁻ }
      where
      open PCut c using (E; sg; p∈; a∈; a⁺; b∈; b⁻)
      open NodeGeom g
      C : Mask
      C = maskOf pts E
      x₁∈ : x₁ ∈ˡ E
      x₁∈ = subst (x₁ ∈ˡ_) (sym eq) (here refl)
      x₂∈ : x₂ ∈ˡ E
      x₂∈ = subst (x₂ ∈ˡ_) (sym eq) (there (here refl))
      p q : Site
      p = proj₁ (covE x₁∈)
      q = proj₁ (covE x₂∈)
      pm : p ∈ C
      pm = inside-at p (proj₂ (covE x₁∈)) x₁∈
      qm : q ∈ C
      qm = inside-at q (proj₂ (covE x₂∈)) x₂∈
      C⊆meet : ∀ {i} → i ∈ C → i ∈ meet (Vec.map sg pts) (maskOf pts Z) C
      C⊆meet m = x∈p∩q⁺ (x∈p∪q⁺ (inj₂ m) , x∈p∪q⁺ (inj₂ m))
      ne : Nonempty (maskOf pts Z)
      ne = ne-Z c cov
      ne⁺ : Nonempty (Y⁺ᵐ (Vec.map sg pts) (maskOf pts Z) C)
      ne⁺ = ne⁺-of c cov
      ne⁻ : Nonempty (Y⁻ᵐ (Vec.map sg pts) (maskOf pts Z) C)
      ne⁻ = ne⁻-of c cov

    ---------------------------------------------------------------
    -- Trees of node facts.

    covZ : ∀ {Z} (c : PCut Z) (l : PTree (Y⁺ c)) (r : PTree (Y⁻ c)) → Covers pts (sites (node c l r)) → Covers pts Z
    covZ c l r cov m = cov (∈-++⁺ˡ m)
    covL : ∀ {Z} (c : PCut Z) (l : PTree (Y⁺ c)) (r : PTree (Y⁻ c)) → Covers pts (sites (node c l r)) → Covers pts (sites l)
    covL {Z} c l r cov m = cov (∈-++⁺ʳ Z (∈-++⁺ˡ m))
    covR : ∀ {Z} (c : PCut Z) (l : PTree (Y⁺ c)) (r : PTree (Y⁻ c)) → Covers pts (sites (node c l r)) → Covers pts (sites r)
    covR {Z} c l r cov m = cov (∈-++⁺ʳ Z (∈-++⁺ʳ (sites l) m))
    covE : ∀ {Z} (c : PCut Z) (l : PTree (Y⁺ c)) (r : PTree (Y⁻ c)) → Covers pts (sites (node c l r)) → Covers pts (PCut.E c)
    covE {Z} c l r cov m = covL c l r cov (head⊆sites l (∈-++⁺ʳ (open⁺ (PCut.sg c) Z) m))

    -- Leaves are nonnegative; each node has the crossings as seam list and its geometric facts.
    Facts : ∀ {Z} (t : PTree Z) → Covers pts (sites t) → Set
    Facts {Z} (leaf _) cov = 0# ≤ e (maskOf pts Z)
    Facts {Z} (node c l r) cov =
      Σ Point λ x₁ → Σ Point λ x₂ → Σ (PCut.E c ≡ x₁ ∷ x₂ ∷ []) λ eq →
        NodeGeom pts c (proj₁ (covE c l r cov (subst (x₁ ∈ˡ_) (sym eq) (here refl))))
                       (proj₁ (covE c l r cov (subst (x₂ ∈ˡ_) (sym eq) (there (here refl)))))
        × Facts l (covL c l r cov) × Facts r (covR c l r cov)

    Valid-subst : ∀ {A B} (eq : A ≡ B) {t : CT.CutTree A} → Valid t → Valid (subst CT.CutTree eq t)
    Valid-subst refl v = v

    valid-flat : ∀ {Z} (t : PTree Z) (cov : Covers pts (sites t)) → Facts t cov → Valid (flatten pts inj t cov)
    valid-flat (leaf _) cov f = vleaf f
    valid-flat (node c l r) cov (x₁ , x₂ , eq , g , fl , fr) =
      vnode (node-of c (covZ c l r cov) x₁ x₂ eq (covE c l r cov) g)
        (Valid-subst _ (valid-flat l (covL c l r cov) fl))
        (Valid-subst _ (valid-flat r (covR c l r cov) fr))

    -- A.9 for the tree: e(Z) = w(Z) − δ(Z) ≥ 0 at the root mask.
    e-nonneg-root : ∀ {Z} (t : PTree Z) (cov : Covers pts (sites t)) → Facts t cov → 0# ≤ e (maskOf pts Z)
    e-nonneg-root t cov f = nonneg (valid-flat t cov f)
