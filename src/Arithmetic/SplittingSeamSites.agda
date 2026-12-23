{-# OPTIONS --safe --without-K #-}
-- Seam extremes over (Z ∩ line) ∪ C (Eto, Lemma A.9, with added sites).
--
-- Let C be a set of added sites (crossing points stored among the sites)
-- lying on the splitting line. The seam is K = (Z ∩ line) ∪ C, nonempty since
-- it contains i. `seamC` returns the minimiser and maximiser of
-- k ↦ ⟨P j − P i, P k⟩ over K; the mask E of size ≤ 2 satisfies E ⊆ K, and
-- every site of K lies on the segment between the extremes (`seamC-seg`).
-- With C = ∅ this is Arithmetic.SplittingSeam.
module Arithmetic.SplittingSeamSites where

open import Arithmetic.ConvexSplit using (Point; diff)
open import Arithmetic.CutTreeMeasure using (online)
open import Arithmetic.LineBetween
open import Arithmetic.Orientation
open import Arithmetic.SeamExtremes
open import Arithmetic.Segment using (Seg)
open import Arithmetic.SplittingChooser
open import Arithmetic.SplittingSeam using (along)
open import Arithmetic.UpperGeometry using (pos-from-prod; 0≤sq; pp*)
open import Arithmetic.EuclidLength using (norm²; dot)
open import Arithmetic.ProjectionChain using (cross)
open import Arithmetic.LineBetween using (line-seg)
open import Data.Fin.Base using (Fin)
open import Data.Fin.Subset using (Subset; _∈_; _∪_; _⊆_; ∣_∣; Nonempty)
open import Data.Fin.Subset.Properties using (x∈p∪q⁺; x∈p∪q⁻)
open import Data.Nat.Base using (ℕ; _≤_)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Rational.Base using (ℚ; 0ℚ; _+_; _-_; _*_; -_) renaming (_≤_ to _≤ℚ_; _<_ to _<_)
import Data.Rational.Properties as Q
open import Data.Rational.Tactic.RingSolver using (solve-∀)
open import Data.Sum.Base using (inj₁; inj₂)
open import Data.Vec.Base using (Vec)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong₂; subst; subst₂)

private
  cross-diff : ∀ p q r s → orient p q r ≡ 0ℚ → orient p q s ≡ 0ℚ → cross (diff q p) (diff r s) ≡ 0ℚ
  cross-diff p@(p₁ , p₂) q@(q₁ , q₂) r@(r₁ , r₂) s@(s₁ , s₂) hr hs =
    trans (lem p₁ p₂ q₁ q₂ r₁ r₂ s₁ s₂) (trans (cong₂ _-_ hr hs) (Q.+-inverseʳ 0ℚ))
    where
    lem : ∀ p₁ p₂ q₁ q₂ r₁ r₂ s₁ s₂ →
      (q₁ - p₁) * (r₂ - s₂) - (q₂ - p₂) * (r₁ - s₁) ≡
      ((q₁ - p₁) * (r₂ - p₂) - (q₂ - p₂) * (r₁ - p₁)) - ((q₁ - p₁) * (s₂ - p₂) - (q₂ - p₂) * (s₁ - p₁))
    lem = solve-∀

  dot-diff : ∀ d r s → dot d (diff r s) ≡ dot d r - dot d s
  dot-diff (d₁ , d₂) (r₁ , r₂) (s₁ , s₂) = lem d₁ d₂ r₁ r₂ s₁ s₂
    where
    lem : ∀ d₁ d₂ r₁ r₂ s₁ s₂ → d₁ * (r₁ - s₁) + d₂ * (r₂ - s₂) ≡ (d₁ * r₁ + d₂ * r₂) - (d₁ * s₁ + d₂ * s₂)
    lem = solve-∀

  0≤sub : ∀ {x y} → y ≤ℚ x → 0ℚ ≤ℚ x - y
  0≤sub {x} {y} h = Q.≤-trans (Q.≤-reflexive (sym (Q.+-inverseʳ y))) (Q.+-monoˡ-≤ (- y) h)

  dot-diff≥ : ∀ d r s → dot d s ≤ℚ dot d r → 0ℚ ≤ℚ dot d (diff r s)
  dot-diff≥ d r s h = subst (0ℚ ≤ℚ_) (sym (dot-diff d r s)) (0≤sub h)

  dot-diff≤ : ∀ d k hi lo → dot d k ≤ℚ dot d hi → dot d (diff k lo) ≤ℚ dot d (diff hi lo)
  dot-diff≤ d k hi lo h = subst₂ _≤ℚ_ (sym (dot-diff d k lo)) (sym (dot-diff d hi lo)) (Q.+-monoˡ-≤ (- dot d lo) h)

  0≤n2 : ∀ v → 0ℚ ≤ℚ norm² v
  0≤n2 (a , b) = subst (_≤ℚ a * a + b * b) (Q.+-identityˡ 0ℚ) (Q.+-mono-≤ (0≤sq a) (0≤sq b))

  pos-norm : ∀ p q r → 0ℚ < orient p q r → 0ℚ < norm² (diff q p)
  pos-norm p@(p₁ , p₂) q@(q₁ , q₂) r@(r₁ , r₂) h = pos-from-prod (0≤n2 (diff r p)) (subst (0ℚ <_) (Q.*-comm (norm² (diff q p)) (norm² (diff r p))) big)
    where
    c = orient p q r
    lag : ∀ p₁ p₂ q₁ q₂ r₁ r₂ →
      ((q₁ - p₁) * (q₁ - p₁) + (q₂ - p₂) * (q₂ - p₂)) * ((r₁ - p₁) * (r₁ - p₁) + (r₂ - p₂) * (r₂ - p₂)) ≡
      ((q₁ - p₁) * (r₁ - p₁) + (q₂ - p₂) * (r₂ - p₂)) * ((q₁ - p₁) * (r₁ - p₁) + (q₂ - p₂) * (r₂ - p₂))
      + ((q₁ - p₁) * (r₂ - p₂) - (q₂ - p₂) * (r₁ - p₁)) * ((q₁ - p₁) * (r₂ - p₂) - (q₂ - p₂) * (r₁ - p₁))
    lag = solve-∀
    big : 0ℚ < norm² (diff q p) * norm² (diff r p)
    big = Q.<-≤-trans (pp* h h) (subst (c * c ≤ℚ_) (sym (lag p₁ p₂ q₁ q₂ r₁ r₂))
            (Q.≤-trans (Q.≤-reflexive (sym (Q.+-identityˡ _))) (Q.+-monoˡ-≤ _ (0≤sq (dot (diff q p) (diff r p))))))

module _ {n : ℕ} (pts : Vec Point n) (C : Subset n) where

  -- The seam with added sites.
  seamSet : ∀ {Z} → SplitWitness pts Z → Subset n
  seamSet {Z} w = online (seamSigns pts (proj₁ w) (proj₁ (proj₂ w))) Z ∪ C

  record SeamC {Z : Subset n} (w : SplitWitness pts Z) : Set where
    constructor seamOf
    i = proj₁ w
    j = proj₁ (proj₂ w)
    field
      lo hi : Fin n
      lo∈ : lo ∈ seamSet w
      hi∈ : hi ∈ seamSet w
      bounds : ∀ {k} → k ∈ seamSet w → along pts i j lo ≤ℚ along pts i j k × along pts i j k ≤ℚ along pts i j hi

  private
    seamC-ne : ∀ {Z} (w : SplitWitness pts Z) → Nonempty (seamSet w)
    seamC-ne {Z} (i , j , _ , _ , (i∈ , _) , _) =
      i , x∈p∪q⁺ (inj₁ (⇒online pts i j Z i i∈ (orient-same₂ (P pts i) (P pts j))))

    mk : ∀ {Z : Subset n} (w : SplitWitness pts Z) →
      (Σ (Fin n) λ lo → Σ (Fin n) λ hi → lo ∈ seamSet w × hi ∈ seamSet w ×
        (∀ {k} → k ∈ seamSet w → along pts (proj₁ w) (proj₁ (proj₂ w)) lo ≤ℚ along pts (proj₁ w) (proj₁ (proj₂ w)) k ×
          along pts (proj₁ w) (proj₁ (proj₂ w)) k ≤ℚ along pts (proj₁ w) (proj₁ (proj₂ w)) hi)) → SeamC w
    mk w (lo , hi , lo∈ , hi∈ , bnd) = seamOf lo hi lo∈ hi∈ bnd

  -- abstract: clients never unfold the search over the seam.
  abstract
    seamC : ∀ {Z} (w : SplitWitness pts Z) → SeamC w
    seamC w = mk w (extremes (along pts (proj₁ w) (proj₁ (proj₂ w))) (seamSet w) (seamC-ne w))

  seamMaskC : ∀ {Z} (w : SplitWitness pts Z) → Subset n
  seamMaskC w = extremeMask (SeamC.lo (seamC w)) (SeamC.hi (seamC w))

  seamMaskC≤2 : ∀ {Z} (w : SplitWitness pts Z) → ∣ seamMaskC w ∣ ≤ 2
  seamMaskC≤2 w = extremeMask≤2 (SeamC.lo (seamC w)) (SeamC.hi (seamC w))

  seamMaskC-⊆ : ∀ {Z} (w : SplitWitness pts Z) → seamMaskC w ⊆ seamSet w
  seamMaskC-⊆ w = extremeMask-⊆ (SeamC.lo∈ (seamC w)) (SeamC.hi∈ (seamC w))

  -- Sites of K are collinear when the added sites are.
  onLine : ∀ {Z} (w : SplitWitness pts Z) →
    (∀ {k} → k ∈ C → orient (P pts (proj₁ w)) (P pts (proj₁ (proj₂ w))) (P pts k) ≡ 0ℚ) →
    ∀ {k} → k ∈ seamSet w → orient (P pts (proj₁ w)) (P pts (proj₁ (proj₂ w))) (P pts k) ≡ 0ℚ
  onLine {Z} w hC {k} m with x∈p∪q⁻ _ C m
  ... | inj₁ k∈ = proj₂ (online⇒ pts (proj₁ w) (proj₁ (proj₂ w)) Z k k∈)
  ... | inj₂ k∈ = hC k∈

  -- Every site of the seam lies between the extremes.
  seamC-seg : ∀ {Z} (w : SplitWitness pts Z) →
    (∀ {k} → k ∈ C → orient (P pts (proj₁ w)) (P pts (proj₁ (proj₂ w))) (P pts k) ≡ 0ℚ) →
    ∀ {k} → k ∈ seamSet w → Seg (P pts (SeamC.lo (seamC w))) (P pts (SeamC.hi (seamC w))) (P pts k)
  seamC-seg w@(i , j , u , v , _ , _ , pos , _) hC {k} k∈ =
    line-seg (diff (P pts j) (P pts i)) (P pts lo) (P pts hi) (P pts k) (pos-norm (P pts i) (P pts j) (P pts u) pos)
      (cross-diff (P pts i) (P pts j) (P pts hi) (P pts lo) (onLine w hC (SeamC.hi∈ S)) (onLine w hC (SeamC.lo∈ S)))
      (cross-diff (P pts i) (P pts j) (P pts k) (P pts lo) (onLine w hC k∈) (onLine w hC (SeamC.lo∈ S)))
      (dot-diff≥ (diff (P pts j) (P pts i)) (P pts k) (P pts lo) (proj₁ (SeamC.bounds S k∈)))
      (dot-diff≤ (diff (P pts j) (P pts i)) (P pts k) (P pts hi) (P pts lo) (proj₂ (SeamC.bounds S k∈)))
    where
    S = seamC w
    lo = SeamC.lo S
    hi = SeamC.hi S
