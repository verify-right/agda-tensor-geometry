{-# OPTIONS --safe --without-K #-}
-- Lemma A.9 (e(Z) ≥ 0 for every finite nonempty Z), derived by induction on |Z|, and Lemma A.10
-- over lists (Arithmetic.EdgeCutListsOrdered.Over″.a10-edge″) without the hypothesis A9.
--
-- Eto, The Integers We Thought We Knew, Lemma A.9 (induction on |Z| via A.8, A.7(a), A.6(a,b), A.4(c)),
-- https://hexagonmath.org/pdf/2612.04265v1#page=45
--
-- Induction step. Z has an A.9 node (p, q, a, b ∈ Z, orient p q a > 0 > orient p q b;
-- Arithmetic.A9Chooser.node-dec) or none. With a node, let E = [x₁, x₂] be the crossings of the
-- line pq with conv Z (Arithmetic.EdgeCutCrossingsOrdered) and
--   Y± = open± Z ++ E,   |Y±| < |Z|   (Arithmetic.A9Node.mk-cutZ, PointCutTree.Y⁺<, Y⁻<).
-- The edge cut `mk-cut` of Z ++ E along the same line has the same pieces, since E lies on the
-- line (Arithmetic.PointCutParts.Y⁺-++). Lemma A.8 (`At.split`, NodeGeomHyp from
-- Arithmetic.EdgeCutNodeHyp) and the induction hypothesis on Y⁺, Y⁻ give
-- 0 ≤ e(Y⁺) + e(Y⁻) ≤ e(Z ++ E) = e(Z). With no node, Z is collinear or a triangle
-- (Arithmetic.A9LeafClassification) and `LeafLaws` applies.
--
-- Price law of the leaves (`LeafLaws.triple`): 0 ≤ e{a, b, c} for all points a, b, c, that is
-- δ{a, b, c} ≤ w{a, b, c}. For distinct points this is the triangle bound 2δ ≤ |ab| + |bc| + |ca|
-- (Lemma A.5) with w = half the perimeter (A.6(b)); for a = b it is δ{a, c} ≤ |ac| (A.4(b), k = 1)
-- with w{a, c} = |ac| (A.6(b)). A collinear set has the hull of its extreme pair {a, c} = {a, c, c}.
-- `LeafLaws` is not a consequence of `ListPrice`.
module Arithmetic.A9Induction where

open import Arithmetic.A9Chooser using (node-dec)
open import Arithmetic.A9LeafClassification using (leaf-classification⁺; Triangle)
open import Arithmetic.A9Node using (mk-cutZ)
open import Arithmetic.A10FlatOffline using (module Flat)
open import Arithmetic.ConvexSplit using (Point)
open import Arithmetic.EdgeCutCrossingsOrdered using (crossings-ordered)
open import Arithmetic.EdgeCutGeometry
open import Arithmetic.EdgeCutListsOrdered using (module Over″)
open import Arithmetic.EdgeCutNodeHyp using (CrossingEdge; module Node)
open import Arithmetic.EdgeCutLists using (module Over)
open import Arithmetic.Halving using (DistribOverSum)
open import Arithmetic.LengthHomogeneity using (Homogeneous)
open import Arithmetic.LengthLaws using (LengthLaws)
open import Arithmetic.Orientation using (orient)
open import Arithmetic.OrderedGroup using (OrderedAbelianGroup; Scaling)
open import Arithmetic.PlanarEdgeSeparation using (NonCollinear)
open import Arithmetic.PlanarHull using (InHull; hull-point)
open import Arithmetic.PlanarHullCollinear using (extreme-pair)
open import Arithmetic.PointCutParts using (Y⁺-++; Y⁻-++)
open import Arithmetic.PointCutTree using (PCut; Y⁺; Y⁻; Y⁺<; Y⁻<)
import Arithmetic.ListPrice
open import Data.Empty using (⊥)
open import Data.List.Base using (List; []; _∷_; _++_; length)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Membership.Propositional.Properties using (∈-++⁺ˡ; ∈-++⁺ʳ; ∈-++⁻)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Nat.Base using (_<_)
open import Data.Nat.Induction using (<-rec)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂; ∃)
open import Data.Rational.Base using (0ℚ) renaming (_<_ to _<ℚ_)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Level using () renaming (zero to lzero)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst)

module Over‴ (G : OrderedAbelianGroup lzero lzero) (L : LengthLaws G) (S : Scaling G)
  (D : DistribOverSum G S) (H : Homogeneous G L S)
  (ℓ : Point → OrderedAbelianGroup.Carrier G) (isℓ : ∀ e → LengthLaws.IsLen L e (ℓ e))
  (total : ∀ v → ∃ λ a → LengthLaws.IsLen L v a)
  (let open OrderedAbelianGroup G renaming (Carrier to V))
  (δL : List Point → V) (P : Arithmetic.ListPrice.ListPrice G δL) where

  open Arithmetic.ListPrice.ListPrice P
  open Over G L S D H ℓ isℓ total δL P using (eL; _⊑_; module At; eL-hull; eL-point; eL-hull-invariant)
  open Node G L S D H ℓ isℓ total δL P using (PriceConverseLaws; module PL; module Build)
  module F = Flat G L S D H ℓ isℓ total δL P
  module O″ = Over″ G L S D H ℓ isℓ total δL P

  -- The price law of the leaves of the A.9 tree.
  record LeafLaws : Set where
    field
      triple : ∀ a b c → 0# ≤ eL (a ∷ b ∷ c ∷ [])

  -- The hypotheses of Lemma A.9 and A.10 (Over″.Hyp″ without A9, with LeafLaws).
  record Hyp‴ : Set where
    field
      leaf : LeafLaws
      prices : ∀ W → PL.EuclideanPriceLaws W
      converse : ∀ W → PriceConverseLaws W
      edges : ∀ (p q : Point) {Z a b} (a∈ : a ∈ Z) (a⁺ : 0ℚ <ℚ orient p q a)
        (b∈ : b ∈ Z) (b⁻ : orient p q b <ℚ 0ℚ) (ip : InHull Z p) (iq : InHull Z q) (p≢q : p ≡ q → ⊥) →
        CrossingEdge Z (Crossings.E (crossings-ordered p q Z a∈ a⁺ b∈ b⁻ ip iq p≢q))

  module _ (h : Hyp‴) where
    open Hyp‴ h
    open LeafLaws leaf

    eL-members : ∀ {A B} → (∀ {w} → w ∈ B → w ∈ A) → (∀ {w} → w ∈ A → w ∈ B) → eL A ≡ eL B
    eL-members f g = eL-hull (hull-sub g) (hull-sub f)

    -- Leaves: triangles and collinear sets.
    leaf-nonneg : ∀ {Z} → (∀ {x y z} → x ∈ Z → y ∈ Z → z ∈ Z → orient x y z ≡ 0ℚ) ⊎ Triangle Z →
      ∀ {x} → x ∈ Z → 0# ≤ eL Z
    leaf-nonneg {Z} (inj₂ (x , y , z , x∈ , y∈ , z∈ , cover)) _ =
      ≤-trans (triple x y z) (≤-reflexive (eL-members {x ∷ y ∷ z ∷ []} {Z} back fwd))
      where
      fwd : ∀ {w} → w ∈ x ∷ y ∷ z ∷ [] → w ∈ Z
      fwd (here refl) = x∈
      fwd (there (here refl)) = y∈
      fwd (there (there (here refl))) = z∈
      back : ∀ {w} → w ∈ Z → w ∈ x ∷ y ∷ z ∷ []
      back m with cover m
      ... | inj₁ refl = here refl
      ... | inj₂ (inj₁ refl) = there (here refl)
      ... | inj₂ (inj₂ refl) = there (there (here refl))
    leaf-nonneg {Z} (inj₁ col) {x} x∈ with extreme-pair col x∈
    ... | a , c , ep =
      ≤-trans (triple a c c) (≤-reflexive (trans eqPair eqZ))
      where
      pr = F.pair-hull col ep
      eqZ : eL (a ∷ c ∷ []) ≡ eL Z
      eqZ = eL-hull (proj₁ pr) (proj₂ pr)
      eqPair : eL (a ∷ c ∷ c ∷ []) ≡ eL (a ∷ c ∷ [])
      eqPair = eL-hull (hull-sub back₁) (hull-sub back₂)
        where
        back₁ : ∀ {w} → w ∈ a ∷ c ∷ c ∷ [] → w ∈ a ∷ c ∷ []
        back₁ (here refl) = here refl
        back₁ (there (here refl)) = there (here refl)
        back₁ (there (there (here refl))) = there (here refl)
        back₂ : ∀ {w} → w ∈ a ∷ c ∷ [] → w ∈ a ∷ c ∷ c ∷ []
        back₂ (here refl) = here refl
        back₂ (there (here refl)) = there (here refl)

    -- NodeGeomHyp of the edge cut (as Over″.geomH).
    geomH : ∀ (p q : Point) {Z a b} (a∈ : a ∈ Z) (a⁺ : 0ℚ <ℚ orient p q a)
      (b∈ : b ∈ Z) (b⁻ : orient p q b <ℚ 0ℚ) (ip : InHull Z p) (iq : InHull Z q) (p≢q : p ≡ q → ⊥) →
      let cr = crossings-ordered p q Z a∈ a⁺ b∈ b⁻ ip iq p≢q in
      At.GeomHyp (Z ++ Crossings.E cr) (mk-cut cr a∈ a⁺ b∈ b⁻) (Crossings.x₁ cr) (Crossings.x₂ cr) refl
        (λ {x} m → ∈-++⁺ʳ Z m)
    geomH p q {Z} a∈ a⁺ b∈ b⁻ ip iq p≢q = Build.Fields.nodeGeomHyp p q Z a∈ a⁺ b∈ b⁻ ip iq p≢q
      (converse W) (edges p q a∈ a⁺ b∈ b⁻ ip iq p≢q) (prices W)
      where W = Z ++ Crossings.E (crossings-ordered p q Z a∈ a⁺ b∈ b⁻ ip iq p≢q)

    -- One node: 0 ≤ e(Y⁺), 0 ≤ e(Y⁻) give 0 ≤ e(Z).
    node-nonneg : ∀ {Z p q a b} (p∈ : p ∈ Z) (q∈ : q ∈ Z) (a∈ : a ∈ Z) (b∈ : b ∈ Z) (p≢q : p ≡ q → ⊥)
      (a⁺ : 0ℚ <ℚ orient p q a) (b⁻ : orient p q b <ℚ 0ℚ) →
      let cr = crossings-ordered p q Z a∈ a⁺ b∈ b⁻ (hull-point p∈) (hull-point q∈) p≢q in
      0# ≤ eL (Y⁺ (mk-cutZ cr p∈ q∈ p≢q a∈ a⁺ b∈ b⁻)) → 0# ≤ eL (Y⁻ (mk-cutZ cr p∈ q∈ p≢q a∈ a⁺ b∈ b⁻)) →
      0# ≤ eL Z
    node-nonneg {Z} {p} {q} {a} {b} p∈ q∈ a∈ b∈ p≢q a⁺ b⁻ ih⁺ ih⁻ =
      ≤-trans (≤-reflexive (sym (+-identityˡ 0#)))
        (≤-trans (+-mono-≤ ih⁺ ih⁻)
          (≤-trans (≤-reflexive (cong₂ _+_ (cong eL (sym (Y⁺-++ (edgeSign p q) Z E′ (PCut.E-line c))))
                                           (cong eL (sym (Y⁻-++ (edgeSign p q) Z E′ (PCut.E-line c))))))
            (≤-trans (At.split (Z ++ E′) c x₁ x₂ refl (λ {x} m → ∈-++⁺ʳ Z m)
                       (geomH p q a∈ a⁺ b∈ b⁻ ip iq p≢q))
                     (≤-reflexive eq))))
      where
      ip = hull-point p∈
      iq = hull-point q∈
      cr = crossings-ordered p q Z a∈ a⁺ b∈ b⁻ ip iq p≢q
      open Crossings cr using (x₁; x₂; in₁; in₂) renaming (E to E′)
      c = mk-cut cr a∈ a⁺ b∈ b⁻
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

    -- Lemma A.9.
    A9-all : ∀ {Z x} → x ∈ Z → 0# ≤ eL Z
    A9-all {Z} {x} x∈ = <-rec (λ m → ∀ Z → length Z ≡ m → ∀ x → x ∈ Z → 0# ≤ eL Z) step (length Z) Z refl x x∈
      where
      step : ∀ m → (∀ {k} → k < m → ∀ Z → length Z ≡ k → ∀ x → x ∈ Z → 0# ≤ eL Z) →
        ∀ Z → length Z ≡ m → ∀ x → x ∈ Z → 0# ≤ eL Z
      step m rec Z refl x x∈ = go (node-dec Z)
        where
        go : _ → 0# ≤ eL Z
        go (inj₁ nn) = leaf-nonneg (leaf-classification⁺ Z nn) x∈
        go (inj₂ (p , q , a , b , p∈ , q∈ , a∈ , b∈ , p≢q , a⁺ , b⁻)) =
          node-nonneg p∈ q∈ a∈ b∈ p≢q a⁺ b⁻
            (rec (Y⁺< cZ) _ refl _ (∈-++⁺ʳ _ (here refl)))
            (rec (Y⁻< cZ) _ refl _ (∈-++⁺ʳ _ (here refl)))
          where
          cr = crossings-ordered p q Z a∈ a⁺ b∈ b⁻ (hull-point p∈) (hull-point q∈) p≢q
          cZ = mk-cutZ cr p∈ q∈ p≢q a∈ a⁺ b∈ b⁻

    -- Lemma A.10 over lists, with A.9 derived.
    a10-edge‴ : ∀ {S S′} → NonCollinear S → S ⊑ S′ → eL S ≤ eL S′
    a10-edge‴ = O″.a10-edge″ record
      { A9 = A9-all ; prices = prices ; converse = converse ; edges = edges }
