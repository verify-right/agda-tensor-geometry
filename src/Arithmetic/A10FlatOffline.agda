{-# OPTIONS --safe --without-K #-}
-- Lemma A.10 comparison e(S) ≤ e(S′) for a collinear S, in the list setting of
-- Arithmetic.EdgeCutLists.
--
-- Eto, The Integers We Thought We Knew, Lemma A.6(b) ("e = 0 on collinear sets"),
-- Lemma A.9 and Theorem A.1(d) (the price of two points is their distance):
-- https://hexagonmath.org/pdf/2612.04265v1#page=45
--
-- Edge cuts cannot reach a flat S. For collinear S the only edge line of conv S is the
-- line ℓ of S, and a cut of Z ⊇ S along ℓ that keeps S has Z⁺ ⊆ ℓ. Lemma A.8 needs
-- points of Z on both open sides of ℓ and yields e(Z⁺) + e(Z⁻) ≤ e(Z), so it is of no
-- use when Z lies on one side of ℓ (take S′ = S ∪ {L, R} with L, R on one side).
-- Eto's A.10 is stated for non-collinear S, and for collinear S the value e(S) = 0
-- is part of A.6(b).
--
-- Proof here. conv S = conv {a, c} for an extreme pair (a, c) of S (PlanarHullCollinear),
-- so eL S = eL {a, c} (eL-hull). The law `PairWire` (eL {p, q} ≤ 0, i.e. δ {p, q} ≥ |pq|)
-- gives eL S ≤ 0, and A9 gives 0 ≤ eL S′.
--
-- The law `PairWire` is not a consequence of `ListPrice` and `Hyp`. For the price
-- δ Z = (max x − min x of Z) the laws of `ListPrice` and the wire law of the far pair
-- L, R on the line y = cy hold, but for the vertical S = {(0,0), (0,1)} and
-- S′ = S ∪ {(±t, 1/2)} one gets eL S = 1 > eL S′ = 2√(t² + 1/4) − 2t for t > 1.
-- (Prices are checked by hand; this is the obstruction to deriving `PairWire` from the
-- horizontal wire law of Arithmetic.A6toA10.Assemble.Price.)
open import Arithmetic.OrderedGroup using (OrderedAbelianGroup; Scaling)
open import Level using () renaming (zero to lzero)
module Arithmetic.A10FlatOffline where

open import Arithmetic.ConvexSplit using (Point)
open import Arithmetic.EdgeCutGeometry using (hull-sub)
open import Arithmetic.EdgeCutLists using (module Over)
open import Arithmetic.Halving using (DistribOverSum)
open import Arithmetic.LengthHomogeneity using (Homogeneous)
open import Arithmetic.LengthLaws using (LengthLaws)
import Arithmetic.ListPrice
open import Arithmetic.PlanarHull using (InHull; hull-seg; hull-empty; hull-point)
open import Arithmetic.PlanarHullCollinear using (Collinear; ExtremePair; extreme-pair; hull⊆seg)
open import Data.Empty using (⊥-elim)
open import Data.List.Base using (List; []; _∷_)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Product.Base using (Σ; _×_; _,_; ∃; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; subst)

module Flat (G : OrderedAbelianGroup lzero lzero) (L : LengthLaws G) (S : Scaling G)
  (D : DistribOverSum G S) (H : Homogeneous G L S)
  (ℓ : Point → OrderedAbelianGroup.Carrier G) (isℓ : ∀ e → LengthLaws.IsLen L e (ℓ e))
  (total : ∀ v → ∃ λ a → LengthLaws.IsLen L v a)
  (let open OrderedAbelianGroup G renaming (Carrier to V))
  (δL : List Point → V) (P : Arithmetic.ListPrice.ListPrice G δL) where

  open Over G L S D H ℓ isℓ total δL P

  -- The price of two points is at least their distance (Theorem A.1(d)).
  PairWire : Set
  PairWire = ∀ p q → eL (p ∷ q ∷ []) ≤ 0#

  -- conv S = conv {a, c} for an extreme pair (a, c).
  pair-hull : ∀ {X a c} → Collinear X → ExtremePair X a c →
    (∀ {y} → InHull (a ∷ c ∷ []) y → InHull X y) × (∀ {y} → InHull X y → InHull (a ∷ c ∷ []) y)
  pair-hull {X} {a} {c} col ep@(a∈ , c∈ , _) =
    hull-sub {a ∷ c ∷ []} {X} (λ { (here refl) → a∈ ; (there (here refl)) → c∈ })
    , (λ {y} h → hull-seg {a ∷ c ∷ []} (here refl) (there (here refl)) (hull⊆seg col ep h))

  -- e = 0 on collinear sets, from the extreme pair.
  eL-collinear : PairWire → ∀ {X x} → Collinear X → x ∈ X → eL X ≤ 0#
  eL-collinear pw {X} col x∈ = go (extreme-pair col x∈)
    where
    go : Σ Point (λ a → Σ Point (λ c → ExtremePair X a c)) → eL X ≤ 0#
    go (a , c , ep) = ≤-trans (≤-reflexive (sym (eL-hull {a ∷ c ∷ []} {X} (proj₁ pr) (proj₂ pr)))) (pw a c)
      where pr = pair-hull col ep

  -- Lemma A.10, comparison step, for collinear S.
  a10-flat : Hyp → PairWire → ∀ {S₀ S′ x} → Collinear S₀ → x ∈ S₀ →
    (∀ {y} → InHull S₀ y → InHull S′ y) → eL S₀ ≤ eL S′
  a10-flat h pw {S₀} {S′} col x∈ sub = ≤-trans (eL-collinear pw col x∈) (Hyp.A9 h (proj₂ (mem S′ (sub (hull-point x∈)))))
    where
    mem : ∀ Z {y} → InHull Z y → ∃ λ z → z ∈ Z
    mem [] hy = ⊥-elim (hull-empty hy)
    mem (z ∷ Z) _ = z , here refl
