{-# OPTIONS --safe --without-K #-}
-- AddPoint for wL (Arithmetic.WListPrice) from the noncollinear case and the segment case.
--
-- Arithmetic.WListMono.wL-mono treats the lists whose hull polygon has noncollinear vertices.
-- `Segment` collects what the remaining lists need: a list whose hull polygon vertices are
-- collinear has width ‖q − p‖ for two of its points p, q (`width-segment`), and every two points
-- of a list are at distance at most its width (`diameter`). Then
--
--   Theorem `addPoint`.  HalfMono → Segment → AddPoint.
open import Arithmetic.ConvexSplit using (Point; diff)
open import Arithmetic.Halving using (DistribOverSum)
open import Arithmetic.LengthHomogeneity using (Homogeneous)
open import Arithmetic.LengthLaws using (LengthLaws)
open import Arithmetic.OrderedGroup using (OrderedAbelianGroup; Scaling)
open import Level using () renaming (zero to lzero)
module Arithmetic.WListAddPoint
  (G : OrderedAbelianGroup lzero lzero) (L : LengthLaws G) (S : Scaling G)
  (D : DistribOverSum G S) (H : Homogeneous G L S)
  (ℓ : Point → OrderedAbelianGroup.Carrier G) (isℓ : ∀ e → LengthLaws.IsLen L e (ℓ e)) where

open import Arithmetic.HullPolygon using (HullRep; hullPolygon)
open import Arithmetic.Orientation using (orient)
open import Arithmetic.PlanarEdgeSeparation using (NonCollinear)
open import Arithmetic.ProjectionChain using (vertices; edges)
import Arithmetic.WListMono as WM
import Arithmetic.WListPrice as WLP
open import Data.List.Base using (List; []; _∷_)
open import Data.List.Membership.Propositional using (_∈_; find; lose)
open import Data.List.Relation.Unary.Any using (any?)
open import Data.Empty using (⊥)
open import Data.List.Relation.Unary.Any using (there)
open import Data.Product.Base using (_×_; _,_; ∃; proj₁; proj₂)
open import Data.Rational.Base using (0ℚ)
open import Data.Rational.Properties using (_≟_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; subst)
open import Relation.Nullary.Decidable using (Dec; yes; no; ¬?)

open OrderedAbelianGroup G using (_≤_; 0#; ≤-refl; ≤-reflexive)
open WLP G L S D H ℓ isℓ using (wL; wL-point; AddPoint)
open WM G L S D H ℓ isℓ using (wL-mono; HalfMono; Zs)

-- Collinear vertices are decidable: a finite search over triples.
nc? : ∀ Z → Dec (NonCollinear Z)
nc? Z with any? (λ p → any? (λ q → any? (λ r → ¬? (orient p q r ≟ 0ℚ)) Z) Z) Z
... | no ¬a = no (λ { (p , q , r , mp , mq , mr , o) →
      ¬a (lose mp (lose mq (lose mr o))) })
... | yes a with find a
...   | p , mp , a₁ with find a₁
...     | q , mq , a₂ with find a₂
...       | r , mr , o = yes (p , q , r , mp , mq , mr , o)

-- The segment case.
¬NC : List Point → Set
¬NC Z = NonCollinear Z → ⊥

record Segment : Set where
  field
    width-segment : ∀ a as → ¬NC (Zs a as) →
      ∃ λ p → ∃ λ q → p ∈ (a ∷ as) × q ∈ (a ∷ as) × wL (a ∷ as) ≡ ℓ (diff q p)
    diameter : ∀ {B p q} → p ∈ B → q ∈ B → ℓ (diff q p) ≤ wL B

-- Stated for an abstract B, so that no hull polygon is evaluated.
segment-step : Segment → ∀ a as B → ¬NC (Zs a as) → (∀ {z} → z ∈ (a ∷ as) → z ∈ B) → wL (a ∷ as) ≤ wL B
segment-step seg a as B ¬nc sub = go (Segment.width-segment seg a as ¬nc)
  where
  go : (∃ λ p → ∃ λ q → p ∈ (a ∷ as) × q ∈ (a ∷ as) × wL (a ∷ as) ≡ ℓ (diff q p)) → wL (a ∷ as) ≤ wL B
  go (p , q , mp , mq , e) = subst (_≤ wL B) (sym e) (Segment.diameter seg (sub mp) (sub mq))

-- Cases on the vertices of the hull polygon, with the decision as an argument.
step : HalfMono → Segment → ∀ a as b bs → Dec (NonCollinear (Zs a as)) →
  (∀ {z} → z ∈ (a ∷ as) → z ∈ (b ∷ bs)) → wL (a ∷ as) ≤ wL (b ∷ bs)
step half seg a as b bs (yes nc) sub = wL-mono half a as b bs nc sub
step half seg a as b bs (no ¬nc) sub = segment-step seg a as (b ∷ bs) ¬nc sub

-- Theorem. Adding a point does not decrease the half-perimeter of the hull.
addPoint : HalfMono → Segment → AddPoint
addPoint half seg x [] = ≤-reflexive (sym (wL-point x))
addPoint half seg x (a ∷ as) = step half seg a as x (a ∷ as) (nc? (Zs a as)) there
