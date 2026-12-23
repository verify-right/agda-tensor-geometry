{-# OPTIONS --safe --without-K #-}
-- The planar cutting witness: `CutWitness` (Arithmetic.FiniteHullBound) for the
-- width model w X = width (poly X) of Arithmetic.ClipWidthCut.
--
-- Theorem `planar-witness`. Given the combinatorial fields of CutWitness and
--
--   hull-geom  an abstract hull certificate Hull Z z gives pts z ∈ conv Z;
--   cert-geom  the hull of Z ∪ C needs only the planar form of `cert`
--              (derived from `cert` and `hull-geom`);
--   a cut X of the walk of poly (Z ∪ C), polygons Q⁺, Q⁻ with the edges of
--              the clipped and the cut-off walk whose vertex hulls are the
--              hulls of the two closed sides (Arithmetic.ClipWidthCut.widths-clip);
--   chord-d    the chord has length d p q,
--
-- the fields `widths`, `hull-w` and `flat-w` hold. The hypotheses on Q⁺, Q⁻
-- are exactly the missing angle-sorted polygons of the clipped walk.
open import Data.Nat.Base using (ℕ)
module Arithmetic.ClipWidthWitness {n : ℕ} where

open import Arithmetic.ClipDecomp using (Cut)
open import Arithmetic.ClipPerimeter using (run; clipped)
open import Arithmetic.ClipWidthCut
open import Arithmetic.ConvexCalculus
open import Arithmetic.ConvexSplit using (Point)
open import Arithmetic.CutMasks using (Sign; closedSide⁺; closedSide⁻; meet)
open import Arithmetic.FiniteHullBound {n} using (module OverG)
open import Arithmetic.Halving using (DistribOverSum)
open import Arithmetic.Intersecting {n} using (module Prices)
open import Arithmetic.LengthHomogeneity using (Homogeneous)
open import Arithmetic.LengthLaws using (LengthLaws)
open import Arithmetic.OrderedGroup using (OrderedAbelianGroup)
open import Arithmetic.OrderedGroup using (Scaling)
open import Arithmetic.PolygonNormalize using (dropZero)
open import Arithmetic.PolygonPerimeter using (sumV)
open import Arithmetic.ProjectionChain using (Polygon; edges; Vec; vertices; neg)
open import Arithmetic.WalkTelescope using (QPlane)
open import Arithmetic.Zonogon using (∈L)
open import Data.Fin.Base using (Fin)
open import Data.Fin.Subset using (Subset; ⁅_⁆; _∈_; _∪_; Nonempty; _⊆_)
open import Data.List.Base using (List; _++_; _∷_; [])
open import Data.List.Relation.Binary.Permutation.Propositional using (_↭_)
open import Data.Product.Base using (_×_; _,_; ∃)
import Data.Vec.Base
open import Level using () renaming (zero to lzero)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

open Calc QPlane using (Conv)

module _ {pts : Fin n → Point} (M : PlanarModel pts)
  (G : OrderedAbelianGroup lzero lzero) (L : LengthLaws G) (S : Scaling G)
  (D : DistribOverSum G S) (H : Homogeneous G L S)
  (ℓ : Point → OrderedAbelianGroup.Carrier G) (isℓ : ∀ e → LengthLaws.IsLen L e (ℓ e))
  (total : ∀ v → ∃ λ a → LengthLaws.IsLen L v a)
  (let open OrderedAbelianGroup G renaming (Carrier to V))
  (δ : Subset n → V)
  (sub : Prices.Intersecting commutativeMonoid _≤_ ≤-reflexive ≤-trans +-mono-≤ δ)
  (point : ∀ p → δ ⁅ p ⁆ ≡ 0#)
  (grows : ∀ {A B} → Nonempty A → A ⊆ B → δ A ≤ δ B)
  (cancel : Prices.Cancel commutativeMonoid _≤_ ≤-reflexive ≤-trans +-mono-≤ δ) where

  private module O = OverG G δ sub point grows cancel (w M G L S D H ℓ isℓ total)

  planar-witness : ∀ {u c p₀ D′ U′} (X : Cut u c p₀ D′ U′)
    (Z : Subset n) (ss : Data.Vec.Base.Vec Sign n) (C : Subset n) (ne : Nonempty Z)
    (cert : ∀ {z} → z ∈ C → O.St.Hull Z z) (p q : Fin n)
    (pk : p ∈ meet ss Z C) (qk : q ∈ meet ss Z C)
    (line : ∀ {z} → z ∈ meet ss Z C → O.St.Between p z q) →
    (hull-geom : ∀ {Z′ z} → O.St.Hull Z′ z → Conv (sites pts Z′) (pts z)) →
    (Q⁺ Q⁻ : Polygon) (q⁺ q⁻ : Vec) →
    edges (PlanarModel.poly M (Z ∪ C)) ↭ D′ ++ U′ → edges Q⁺ ↭ dropZero (clipped X) →
    edges Q⁻ ↭ dropZero (run X ++ neg (sumV (run X)) ∷ []) →
    (∀ {x} → Conv (sites pts (closedSide⁺ ss Z C)) x → Conv (∈L (vertices q⁺ (edges Q⁺))) x) →
    (∀ {x} → Conv (∈L (vertices q⁺ (edges Q⁺))) x → Conv (sites pts (closedSide⁺ ss Z C)) x) →
    (∀ {x} → Conv (sites pts (closedSide⁻ ss Z C)) x → Conv (∈L (vertices q⁻ (edges Q⁻))) x) →
    (∀ {x} → Conv (∈L (vertices q⁻ (edges Q⁻))) x → Conv (sites pts (closedSide⁻ ss Z C)) x) →
    (∀ {l} → LengthLaws.IsLen L (sumV (run X)) l → w M G L S D H ℓ isℓ total (meet ss Z C) ≡ l) →
    LengthLaws.IsLen L (sumV (run X)) (O.St.d p q) →
    ∀ {Z⁺ Z⁻} → Z⁺ ≡ closedSide⁺ ss Z C → Z⁻ ≡ closedSide⁻ ss Z C → O.CutWitness Z Z⁺ Z⁻
  planar-witness X Z ss C ne cert p q pk qk line hull-geom Q⁺ Q⁻ q⁺ q⁻ pP p⁺ p⁻ f⁺ g⁺ f⁻ g⁻ flat chord-d plus minus = record
    { ss = ss ; C = C ; ne = ne ; cert = cert ; p = p ; q = q ; pk = pk ; qk = qk ; line = line
    ; plus = plus ; minus = minus
    ; widths = widths-clip M G L S D H ℓ isℓ total X (closedSide⁺ ss Z C) (closedSide⁻ ss Z C) (Z ∪ C) (meet ss Z C)
        Q⁺ Q⁻ q⁺ q⁻ pP p⁺ p⁻ f⁺ g⁺ f⁻ g⁻ flat
    ; hull-w = hull-w-planar M G L S D H ℓ isℓ total Z C (λ m → hull-geom (cert m))
    ; flat-w = flat chord-d
    }
