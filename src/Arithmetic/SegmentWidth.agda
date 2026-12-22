{-# OPTIONS --safe --without-K #-}
-- The width of a projected segment.
--
-- A hull certificate (Arithmetic.ProjectionHull.Hull) that contains the
-- two sites at the fixed endpoints X and Y has minimum projection
-- dot c X ⊓ dot c Y and maximum projection dot c X ⊔ dot c Y
-- (ProjectionHull.lower/upper give one inequality; membership in the
-- hull gives the other, proved here from the ⊓/⊔ folds). Hence its
-- projected span, maxProj - minProj, is the absolute endpoint
-- difference ∣ dot c X - dot c Y ∣. Summing this span over a list of
-- coefficient vectors, each with its own qualifying hull, is the same
-- additive foldr _+_ 0ℤ convention as Arithmetic.ProjectionCutSum.pieceSum;
-- `weighted-cut-sum` itself is not reused or reproved here.
module Arithmetic.SegmentWidth where

open import Arithmetic.SegmentExtrema using (dot)
import Arithmetic.ProjectionHull as PH

open import Data.Fin.Base using (Fin)
open import Data.Integer.Base
  using (ℤ; +_; -_; _+_; _-_; _*_; _≤_; _⊓_; _⊔_; ∣_∣; 0ℤ)
open import Data.Integer.Properties
  using ( ≤-antisym; ≤-total; ≤-refl; ≤-trans; ⊓-glb; ⊔-lub
        ; i⊓j≤i; i⊓j≤j; i≤i⊔j; i≤j⇒i≤k⊔j
        ; i≤j⇒i⊔j≡j; i≥j⇒i⊔j≡i; i≤j⇒i⊓j≡i; i≥j⇒i⊓j≡j
        ; 0≤i⇒+∣i∣≡i; ∣-i∣≡∣i∣; i≤j⇒0≤j-i
        )
open import Data.Integer.Tactic.RingSolver using (solve-∀)
open import Data.List.Base using (List; []; foldr) renaming (_∷_ to _∷ₗ_)
open import Data.List.NonEmpty using (_∷_; toList)
open import Data.List.Relation.Unary.Any using (Any; here; there)
open import Data.Nat.Base using (ℕ)
open import Data.Sum.Base using (inj₁; inj₂)
open import Relation.Binary.PropositionalEquality
  using (_≡_; refl; sym; trans; cong; cong₂; subst)

-- Pure ring identity used to relate ∣ x - y ∣ and ∣ y - x ∣.
private
  neg-sub : ∀ x y → y - x ≡ - (x - y)
  neg-sub = solve-∀

  -- The weight identities behind the two endpoint sites.
  combo-X-lemma : ∀ x y → (+ 1) * x ≡ (+ 1) * x + (+ 0) * y
  combo-X-lemma = solve-∀

  combo-Y-lemma : ∀ x y → (+ 1) * y ≡ (+ 0) * x + (+ 1) * y
  combo-Y-lemma = solve-∀

-- The projected span of two integers: max - min is the absolute
-- difference. Split on which of x, y is larger and reduce to the
-- defining equation + ∣ i ∣ ≡ i for a nonnegative i.
span-eq : ∀ x y → (x ⊔ y) - (x ⊓ y) ≡ + ∣ x - y ∣
span-eq x y with ≤-total x y
... | inj₁ x≤y =
  trans (cong₂ _-_ (i≤j⇒i⊔j≡j x≤y) (i≤j⇒i⊓j≡i x≤y))
  (trans (sym (0≤i⇒+∣i∣≡i (i≤j⇒0≤j-i x≤y)))
  (trans (cong (λ z → + ∣ z ∣) (neg-sub x y))
         (cong +_ (∣-i∣≡∣i∣ (x - y)))))
... | inj₂ y≤x =
  trans (cong₂ _-_ (i≥j⇒i⊔j≡i y≤x) (i≥j⇒i⊓j≡j y≤x))
        (sym (0≤i⇒+∣i∣≡i (i≤j⇒0≤j-i y≤x)))

module _ {n : ℕ} (X Y : Fin n → ℤ) where

  module _ (c : Fin n → ℤ) where

    -- The site at X: weights a = 1, b = 0, d = 1, point X.
    siteX : PH.Site c X Y
    siteX = PH.site X 1 0 1 refl (λ ()) (λ i → combo-X-lemma (X i) (Y i))

    -- The site at Y: weights a = 0, b = 1, d = 1, point Y.
    siteY : PH.Site c X Y
    siteY = PH.site Y 0 1 1 refl (λ ()) (λ i → combo-Y-lemma (X i) (Y i))

    -- The minimum projection of a site together with a list of further
    -- sites is at most the projection of any site among them, by the
    -- ⊓-fold: either the site is the head (use i⊓j≤i, or reflexivity
    -- for a singleton list) or it occurs further in the fold (use
    -- i⊓j≤j and recurse).
    minProjFrom-∈ : ∀ s0 ss s → Any (s ≡_) (s0 ∷ₗ ss) →
      PH.minProjFrom c X Y s0 ss ≤ PH.proj c X Y s
    minProjFrom-∈ s0 []          s (here eq) =
      subst (λ z → PH.proj c X Y s0 ≤ PH.proj c X Y z) (sym eq) ≤-refl
    minProjFrom-∈ s0 []          s (there ())
    minProjFrom-∈ s0 (s1 ∷ₗ ss') s (here eq) =
      subst (λ z → PH.proj c X Y s0 ⊓ PH.minProjFrom c X Y s1 ss' ≤ PH.proj c X Y z)
            (sym eq) (i⊓j≤i (PH.proj c X Y s0) (PH.minProjFrom c X Y s1 ss'))
    minProjFrom-∈ s0 (s1 ∷ₗ ss') s (there p) =
      ≤-trans (i⊓j≤j (PH.proj c X Y s0) (PH.minProjFrom c X Y s1 ss'))
              (minProjFrom-∈ s1 ss' s p)

    -- The dual statement for the maximum projection and the ⊔-fold.
    maxProjFrom-∈ : ∀ s0 ss s → Any (s ≡_) (s0 ∷ₗ ss) →
      PH.proj c X Y s ≤ PH.maxProjFrom c X Y s0 ss
    maxProjFrom-∈ s0 []          s (here eq) =
      subst (λ z → PH.proj c X Y z ≤ PH.proj c X Y s0) (sym eq) ≤-refl
    maxProjFrom-∈ s0 []          s (there ())
    maxProjFrom-∈ s0 (s1 ∷ₗ ss') s (here eq) =
      subst (λ z → PH.proj c X Y z ≤ PH.proj c X Y s0 ⊔ PH.maxProjFrom c X Y s1 ss')
            (sym eq) (i≤i⊔j (PH.proj c X Y s0) (PH.maxProjFrom c X Y s1 ss'))
    maxProjFrom-∈ s0 (s1 ∷ₗ ss') s (there p) =
      ≤-trans (maxProjFrom-∈ s1 ss' s p) (i≤j⇒i≤k⊔j (PH.proj c X Y s0) ≤-refl)

    -- The minimum projection of a nonempty hull is at most the
    -- projection of each site it contains.
    minProj-∈ : ∀ (h : PH.Hull c X Y) (s : PH.Site c X Y) → Any (s ≡_) (toList h) →
      PH.minProj c X Y h ≤ PH.proj c X Y s
    minProj-∈ (s0 ∷ ss) s p = minProjFrom-∈ s0 ss s p

    -- The maximum projection of a nonempty hull is at least the
    -- projection of each site it contains.
    maxProj-∈ : ∀ (h : PH.Hull c X Y) (s : PH.Site c X Y) → Any (s ≡_) (toList h) →
      PH.proj c X Y s ≤ PH.maxProj c X Y h
    maxProj-∈ (s0 ∷ ss) s p = maxProjFrom-∈ s0 ss s p

    -- A hull containing both endpoint sites has minimum projection
    -- exactly dot c X ⊓ dot c Y: minProj-∈ gives the upper bound
    -- against each endpoint (hence against their ⊓, by ⊓-glb), and
    -- ProjectionHull.lower gives the reverse inequality.
    hull-min-eq : ∀ (h : PH.Hull c X Y) →
      Any (siteX ≡_) (toList h) → Any (siteY ≡_) (toList h) →
      PH.minProj c X Y h ≡ dot c X ⊓ dot c Y
    hull-min-eq h hasX hasY = ≤-antisym
      (⊓-glb (minProj-∈ h siteX hasX) (minProj-∈ h siteY hasY))
      (PH.lower c X Y h)

    -- The dual statement for the maximum projection.
    hull-max-eq : ∀ (h : PH.Hull c X Y) →
      Any (siteX ≡_) (toList h) → Any (siteY ≡_) (toList h) →
      PH.maxProj c X Y h ≡ dot c X ⊔ dot c Y
    hull-max-eq h hasX hasY = ≤-antisym
      (PH.upper c X Y h)
      (⊔-lub (maxProj-∈ h siteX hasX) (maxProj-∈ h siteY hasY))

    -- The projected span of a hull containing both endpoints is the
    -- absolute endpoint difference.
    hull-span : ∀ (h : PH.Hull c X Y) →
      Any (siteX ≡_) (toList h) → Any (siteY ≡_) (toList h) →
      PH.maxProj c X Y h - PH.minProj c X Y h ≡ + ∣ dot c X - dot c Y ∣
    hull-span h hasX hasY =
      trans (cong₂ _-_ (hull-max-eq h hasX hasY) (hull-min-eq h hasX hasY))
            (span-eq (dot c X) (dot c Y))

  -- One item in a family of segment widths: a coefficient vector, a
  -- hull for it containing both endpoint sites, and the witnesses.
  record SegmentItem : Set where
    constructor segItem
    field
      coeff : Fin n → ℤ
      hull  : PH.Hull coeff X Y
      hasX  : Any (siteX coeff ≡_) (toList hull)
      hasY  : Any (siteY coeff ≡_) (toList hull)

  open SegmentItem

  -- The span of one item's hull.
  spanOf : SegmentItem → ℤ
  spanOf it = PH.maxProj (coeff it) X Y (hull it) - PH.minProj (coeff it) X Y (hull it)

  -- The absolute endpoint difference for one item's coefficient vector.
  absOf : SegmentItem → ℤ
  absOf it = + ∣ dot (coeff it) X - dot (coeff it) Y ∣

  -- The weighted sum of spans over a list of items, the same additive
  -- fold as ProjectionCutSum.pieceSum.
  spanSum : List SegmentItem → ℤ
  spanSum = foldr (λ it acc → spanOf it + acc) 0ℤ

  -- The sum of absolute endpoint differences over the same list.
  absSum : List SegmentItem → ℤ
  absSum = foldr (λ it acc → absOf it + acc) 0ℤ

  -- The two sums agree: apply hull-span to each item and add the
  -- results across the list.
  span-sum-eq : ∀ xs → spanSum xs ≡ absSum xs
  span-sum-eq []         = refl
  span-sum-eq (it ∷ₗ xs) =
    cong₂ _+_ (hull-span (coeff it) (hull it) (hasX it) (hasY it)) (span-sum-eq xs)
