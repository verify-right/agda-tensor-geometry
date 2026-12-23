{-# OPTIONS --safe --without-K #-}
-- Every site of Z on the closed positive side of the splitting line lies in
-- the planar convex hull of Y⁺ = (Z ∩ open side⁺) ∪ E, and symmetrically for
-- Y⁻ (Eto, Lemma A.9, hull step; Corollary A.4(c) then gives e(Z±) = e(Y±)).
--
--   hull⁺-site   z ∈ Z, 0 ≤ orient (P i) (P j) (P z) ⇒ P z ∈ conv {P y | y ∈ Y⁺}.
--   hull⁻-site   z ∈ Z, orient (P i) (P j) (P z) ≤ 0 ⇒ P z ∈ conv {P y | y ∈ Y⁻}.
--
-- Sites strictly off the line are in Y± themselves. A site on the line lies
-- between the seam extremes (Arithmetic.LineBetween), hence in conv {lo, hi}.
-- The added sites C of the cut are not covered: they need
-- C ⊆ [lo, hi], i.e. extremes taken over (Z ∩ line) ∪ C.
-- The hull is Arithmetic.PlanarHull.InHull, the planar counterpart of the
-- abstract Hull of Arithmetic.PathHull used by Arithmetic.CutTreeValidG.Node.
module Arithmetic.SplittingHull where

open import Arithmetic.ConvexSplit using (Point; diff)
open import Arithmetic.CutTreeMeasure
open import Arithmetic.EuclidLength using (norm²; dot)
open import Arithmetic.LineBetween
open import Arithmetic.Orientation
open import Arithmetic.PlanarHull
open import Arithmetic.ProjectionChain using (cross)
open import Arithmetic.SeamExtremes
open import Arithmetic.Segment using (Seg; zero-or-pos)
open import Arithmetic.SplittingChooser
open import Arithmetic.SplittingSeam
open import Data.Empty using (⊥-elim)
open import Data.Fin.Base using (Fin)
open import Data.Fin.Subset using (Subset; _∈_; _⊆_)
open import Data.Fin.Subset.Properties using (x∈p∪q⁺; x∈⁅x⁆)
open import Data.List.Base using (List; map)
open import Data.List.Membership.Propositional using () renaming (_∈_ to _∈ˡ_)
open import Data.List.Membership.Propositional.Properties using (∈-map⁺)
open import Data.Nat.Base using (ℕ)
open import Data.Product.Base using (_,_; proj₁; proj₂)
open import Data.Rational.Base using (ℚ; 0ℚ; -_; _-_; _*_; _+_; _≤_; _<_)
import Data.Rational.Properties as Q
open import Data.Rational.Tactic.RingSolver using (solve-∀)
open import Data.Sum.Base using (inj₁; inj₂)
open import Data.Vec.Base using (Vec)
open import Relation.Binary.Definitions using (tri<; tri≈; tri>)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; subst; subst₂)

private
  diff-cross : ∀ p q a b → cross (diff q p) (diff b a) ≡ orient p q b - orient p q a
  diff-cross (p₁ , p₂) (q₁ , q₂) (a₁ , a₂) (b₁ , b₂) = go p₁ p₂ q₁ q₂ a₁ a₂ b₁ b₂
    where
    go : ∀ p₁ p₂ q₁ q₂ a₁ a₂ b₁ b₂ →
      (q₁ - p₁) * (b₂ - a₂) - (q₂ - p₂) * (b₁ - a₁)
      ≡ ((q₁ - p₁) * (b₂ - p₂) - (q₂ - p₂) * (b₁ - p₁)) - ((q₁ - p₁) * (a₂ - p₂) - (q₂ - p₂) * (a₁ - p₁))
    go = solve-∀

  diff-dot : ∀ d a b → dot d (diff b a) ≡ dot d b - dot d a
  diff-dot (d₁ , d₂) (a₁ , a₂) (b₁ , b₂) = go d₁ d₂ a₁ a₂ b₁ b₂
    where
    go : ∀ d₁ d₂ a₁ a₂ b₁ b₂ → d₁ * (b₁ - a₁) + d₂ * (b₂ - a₂) ≡ (d₁ * b₁ + d₂ * b₂) - (d₁ * a₁ + d₂ * a₂)
    go = solve-∀

  0≤sub : ∀ {x y} → x ≤ y → 0ℚ ≤ y - x
  0≤sub {x} {y} h = Q.≤-trans (Q.≤-reflexive (sym (Q.+-inverseʳ x))) (Q.+-monoˡ-≤ (-_ x) h)

  z-z : ∀ {x y} → x ≡ 0ℚ → y ≡ 0ℚ → x - y ≡ 0ℚ
  z-z refl refl = refl

  cross0 : ∀ w → cross (0ℚ , 0ℚ) w ≡ 0ℚ
  cross0 (w₁ , w₂) = go w₁ w₂
    where
    go : ∀ w₁ w₂ → 0ℚ * w₂ - 0ℚ * w₁ ≡ 0ℚ
    go = solve-∀

-- The line direction of a witness is nonzero.
nondeg : ∀ {p q r} → 0ℚ < orient p q r → 0ℚ < norm² (diff q p)
nondeg {p} {q} {r} pos with zero-or-pos (diff q p)
... | inj₂ ok = ok
... | inj₁ e = ⊥-elim (Q.<-irrefl (sym (trans (cong (λ v → cross v (diff r p)) e) (cross0 (diff r p)))) pos)

-- Three sites on the line through p, q with ⟨q − p, ·⟩ ordered are ordered along it.
line-in-seg : ∀ p q r a b c → 0ℚ < orient p q r →
  orient p q a ≡ 0ℚ → orient p q b ≡ 0ℚ → orient p q c ≡ 0ℚ →
  dot (diff q p) a ≤ dot (diff q p) c → dot (diff q p) c ≤ dot (diff q p) b → Seg a b c
line-in-seg p q r a b c pos oa ob oc ac cb = line-seg (diff q p) a b c (nondeg {p} {q} {r} pos)
  (trans (diff-cross p q a b) (z-z ob oa)) (trans (diff-cross p q a c) (z-z oc oa))
  (subst (0ℚ ≤_) (sym (diff-dot (diff q p) a c)) (0≤sub ac))
  (subst₂ _≤_ (sym (diff-dot (diff q p) a c)) (sym (diff-dot (diff q p) a b))
    (Q.+-monoˡ-≤ (-_ (dot (diff q p) a)) cb))

module _ {n : ℕ} (pts : Vec Point n) where

  -- The points of a set of sites.
  Pts : Subset n → List Point
  Pts S = map (P pts) (members S)

  Pts∈ : ∀ {S k} → k ∈ S → P pts k ∈ˡ Pts S
  Pts∈ {S} {k} k∈ = ∈-map⁺ (P pts) (members-∈ k∈)

  -- The seam extremes span the seam.
  seam-seg : ∀ {Z} (w : SplitWitness pts Z) {k} →
    k ∈ online (seamSigns pts (proj₁ w) (proj₁ (proj₂ w))) Z → Seg (P pts (Seam.lo (seam-extremes pts w))) (P pts (Seam.hi (seam-extremes pts w))) (P pts k)
  seam-seg w@(i , j , u , v , _ , _ , pos , _) {k} k∈ = line-in-seg (P pts i) (P pts j) (P pts u) _ _ _ pos
    (proj₂ (online⇒ pts i j _ _ (Seam.lo∈ S))) (proj₂ (online⇒ pts i j _ _ (Seam.hi∈ S)))
    (proj₂ (online⇒ pts i j _ _ k∈)) (proj₁ (Seam.bounds S k∈)) (proj₂ (Seam.bounds S k∈))
    where S = seam-extremes pts w

  hull⁺-site : ∀ {Z} (w : SplitWitness pts Z) {z} → z ∈ Z →
    0ℚ ≤ orient (P pts (proj₁ w)) (P pts (proj₁ (proj₂ w))) (P pts z) →
    InHull (Pts (Y⁺ (seamSigns pts (proj₁ w) (proj₁ (proj₂ w))) Z (seamMask pts w))) (P pts z)
  hull⁺-site w@(i , j , u , v , _) {z} z∈ 0≤o with Q.<-cmp 0ℚ (orient (P pts i) (P pts j) (P pts z))
  ... | tri< pos _ _ = hull-point (Pts∈ (x∈p∪q⁺ (inj₁ (open⁺∋ pts i j _ z z∈ pos))))
  ... | tri≈ _ zero _ = hull-seg (Pts∈ (x∈p∪q⁺ (inj₂ (x∈p∪q⁺ (inj₁ (x∈⁅x⁆ _))))))
        (Pts∈ (x∈p∪q⁺ (inj₂ (x∈p∪q⁺ (inj₂ (x∈⁅x⁆ _)))))) (seam-seg w (⇒online pts i j _ z z∈ (sym zero)))
  ... | tri> _ _ neg = ⊥-elim (Q.≤⇒≯ 0≤o neg)

  hull⁻-site : ∀ {Z} (w : SplitWitness pts Z) {z} → z ∈ Z →
    orient (P pts (proj₁ w)) (P pts (proj₁ (proj₂ w))) (P pts z) ≤ 0ℚ →
    InHull (Pts (Y⁻ (seamSigns pts (proj₁ w) (proj₁ (proj₂ w))) Z (seamMask pts w))) (P pts z)
  hull⁻-site w@(i , j , u , v , _) {z} z∈ o≤0 with Q.<-cmp (orient (P pts (proj₁ w)) (P pts (proj₁ (proj₂ w))) (P pts z)) 0ℚ
  ... | tri< neg _ _ = hull-point (Pts∈ (x∈p∪q⁺ (inj₁ (open⁻∋ pts i j _ z z∈ neg))))
  ... | tri≈ _ zero _ = hull-seg (Pts∈ (x∈p∪q⁺ (inj₂ (x∈p∪q⁺ (inj₁ (x∈⁅x⁆ _))))))
        (Pts∈ (x∈p∪q⁺ (inj₂ (x∈p∪q⁺ (inj₂ (x∈⁅x⁆ _)))))) (seam-seg w (⇒online pts i j _ z z∈ zero))
  ... | tri> _ _ pos = ⊥-elim (Q.≤⇒≯ o≤0 pos)
