{-# OPTIONS --safe --without-K #-}
-- The crossings x₁ X, x₂ X of the cut X of the polygon of Z ∪ C (Arithmetic.CutDataCrossings.X)
-- are the crossings x₁, x₂ of the cut of the polygon of Z, up to order.
--
-- Both pairs are the ends of conv Z ∩ {⟨u,·⟩ = c}:
--   `line-chord` (CutDataCrossings):  conv Z ∩ line ⊆ [x₁, x₂],
--   `LH-X`:                           conv Z ∩ line ⊆ [x₁ X, x₂ X]   (ClipSegmentIn.chord-seg for X),
--   `x₁X-conv`, `x₂X-conv`:           x₁ X, x₂ X ∈ conv Z   (CutCrossHull and the sites of Z ∪ C).
-- Arithmetic.SegmentEndpoints.endpoints then gives, when x₁ ≠ x₂,
--   `identification`: (x₁ X, x₂ X) = (x₁, x₂) or (x₂, x₁).
open import Arithmetic.ClipHull using (x₁; x₂)
open import Arithmetic.ClipPerimeter using (run)
open import Arithmetic.ClipRotate using (Rotation)
open import Arithmetic.ClipRotateSorted using (TOrderedRotation; SortedRotation)
open import Arithmetic.ClipSegmentIn using (chord-seg)
open import Arithmetic.ClipWidthCut using (sites)
open import Arithmetic.ClipZeroOrder using (ZeroOrder)
open import Arithmetic.ConvexCalculus using (module Calc)
open import Arithmetic.ConvexSplit using (Point; add; scale)
open import Arithmetic.CutCrossHull using (cross₁-hull; cross₂-hull)
import Arithmetic.CutDataCrossings as CDC
import Arithmetic.CutDataOf as CD
import Arithmetic.CutSitesExtend as CSE
open import Arithmetic.CutSeamSites using (signOf; located-keep; seam-mask)
open import Arithmetic.ClipDecomp using (Cut)
open import Arithmetic.ProjectionChain using (Vec; dot)
open import Arithmetic.SeamCrossings using (form)
open import Arithmetic.SegmentEndpoints using (Seg; endpoints)
open import Arithmetic.WalkTelescope using (QPlane)
open import Data.Empty using (⊥)
open import Data.Fin.Base using (Fin; _↑ˡ_)
open import Data.Fin.Subset using (Subset; Nonempty; outside; _∈_; _∪_)
open import Data.Fin.Subset.Properties using (x∈p∪q⁺)
open import Data.Nat.Base using (ℕ; _+_)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Data.Rational.Base using (ℚ; 0ℚ; 1ℚ; _<_; _≤_) renaming (_+_ to _+ℚ_; _*_ to _*ℚ_)
import Data.Rational.Properties as Q
open import Data.Rational.Tactic.RingSolver using (solve-∀)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂; [_,_]′)
import Data.Vec.Base as V
import Data.Vec.Properties as VP
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂)

module Arithmetic.CutCrossingsOrdered {n : ℕ} (pts : V.Vec Point n) (u : Vec) (c : ℚ) (Z : Subset n)
  (ne : Nonempty Z) {a b : Fin n} (ma : a ∈ Z) (mb : b ∈ Z)
  (a<c : dot u (V.lookup pts a) < c) (c<b : c < dot u (V.lookup pts b)) where


open Calc QPlane using (Conv; gen; conv-mono; conv-idem)

c₁ c₂ : Point
c₁ = CDC.crossing₁ pts u c Z ne {a} {b} ma mb a<c c<b
c₂ = CDC.crossing₂ pts u c Z ne {a} {b} ma mb a<c c<b

private
  unit-pt : ∀ p → add (scale 1ℚ p) (scale 0ℚ p) ≡ p
  unit-pt (p₁ , p₂) = cong₂ _,_ (l p₁) (l p₂)
    where
    l : ∀ a → 1ℚ *ℚ a +ℚ 0ℚ *ℚ a ≡ a
    l = solve-∀

  P₀ = V.lookup pts
  P′ = V.lookup (CDC.pts′ pts u c Z ne {a} {b} ma mb a<c c<b)
  Z′ : Subset (n + 2)
  Z′ = Z V.++ V.replicate 2 outside
  C′ : Subset (n + 2)
  C′ = seam-mask pts (c₁ V.∷ c₂ V.∷ V.[])
  Zc′ = Z′ ∪ C′

  neZc′ : Nonempty Zc′
  neZc′ = (proj₁ ne ↑ˡ 2) , x∈p∪q⁺ (inj₁ (VP.lookup⇒[]= (proj₁ ne ↑ˡ 2) Z′
    (proj₁ (proj₂ (located-keep pts (c₁ V.∷ c₂ V.∷ V.[]) {S = Z} (proj₁ ne , VP.[]=⇒lookup (proj₂ ne) , refl))))))

  module W = CDC.Whole P′ Zc′ neZc′ u

-- The cut of the polygon of Z ∪ C and its crossings.
X = CDC.X pts u c Z ne {a} {b} ma mb a<c c<b

x₁X x₂X : Point
x₁X = x₁ X
x₂X = x₂ X

x₁X-line : dot u x₁X ≡ c
x₁X-line = Cut.exit-line X

x₂X-line : dot u x₂X ≡ c
x₂X-line = Cut.entry-line X

private
  -- Generic in the generating set S and the two crossings q₁ q₂.
  extend-conv : ∀ (S : Point → Set) (q₁ q₂ : Point) → Conv S q₁ → Conv S q₂ →
    ∀ {p} → S p ⊎ (p ≡ q₁ ⊎ p ≡ q₂) → Conv S p
  extend-conv S q₁ q₂ h₁ h₂ = [ gen , [ (λ { refl → h₁ }) , (λ { refl → h₂ }) ]′ ]′

  sitesZc : ∀ {p} → sites P′ Zc′ p → Conv (sites P₀ Z) p
  sitesZc s = extend-conv (sites P₀ Z) c₁ c₂
    (CDC.crossing₁-conv pts u c Z ne {a} {b} ma mb a<c c<b)
    (CDC.crossing₂-conv pts u c Z ne {a} {b} ma mb a<c c<b)
    (CSE.sites-Zc⁻ pts c₁ c₂ Z (signOf (form u c)) s)

x₁X-conv : Conv (sites P₀ Z) x₁X
x₁X-conv = conv-idem (conv-mono sitesZc (conv-idem (conv-mono W.whole⁻ (cross₁-hull X))))

x₂X-conv : Conv (sites P₀ Z) x₂X
x₂X-conv = conv-idem (conv-mono sitesZc (conv-idem (conv-mono W.whole⁻ (cross₂-hull X))))

-- The line meets conv Z only in [x₁ X, x₂ X].
LH-X : ∀ {x} → Conv (sites P₀ Z) x → dot u x ≡ c → Seg x₁X x₂X x
LH-X {x} cx l = chord-seg (Rotation.falling R) (Rotation.rising R)
  (SortedRotation.D-sorted (TOrderedRotation.sorted T)) (SortedRotation.U-sorted (TOrderedRotation.sorted T))
  (ZeroOrder.U-zero (TOrderedRotation.zeros T)) (ZeroOrder.D-zero (TOrderedRotation.zeros T)) X
  hx hx (Q.nonNegative⁻¹ 1ℚ) Q.≤-refl (Q.+-identityʳ 1ℚ) (trans (cong (dot u) (unit-pt x)) l)
  |> fin
  where
  T = CD.rotOf {n + 2} P′ Zc′ u
  R = SortedRotation.base (TOrderedRotation.sorted T)
  hx = conv-idem (conv-mono W.whole⁺ (conv-mono (λ s → CSE.sites-Zc⁺ pts c₁ c₂ Z (signOf (form u c)) (inj₁ s)) cx))
  fin : _ → Seg x₁X x₂X x
  fin (α , β , nα , nβ , s , e) = α , β , nα , nβ , s , trans (sym (unit-pt x)) e
  _|>_ : ∀ {A B : Set} → A → (A → B) → B
  v |> f = f v

-- The crossings agree up to order.
identification : (c₁ ≡ c₂ → ⊥) → (x₁X ≡ c₁ × x₂X ≡ c₂) ⊎ (x₁X ≡ c₂ × x₂X ≡ c₁)
identification nc = endpoints nc
  (CDC.line-chord pts u c Z ne {a} {b} ma mb a<c c<b x₁X-conv x₁X-line)
  (CDC.line-chord pts u c Z ne {a} {b} ma mb a<c c<b x₂X-conv x₂X-line)
  (LH-X (CDC.crossing₁-conv pts u c Z ne {a} {b} ma mb a<c c<b) (CDC.crossing₁-line pts u c Z ne {a} {b} ma mb a<c c<b))
  (LH-X (CDC.crossing₂-conv pts u c Z ne {a} {b} ma mb a<c c<b) (CDC.crossing₂-line pts u c Z ne {a} {b} ma mb a<c c<b))
