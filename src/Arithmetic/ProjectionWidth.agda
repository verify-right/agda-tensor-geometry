{-# OPTIONS --safe --without-K #-}
-- The width of three integers is half the sum of their pairwise distances.
--
-- For integers x, y, z put
--
--   width x y z     = max(x, y, z) − min(x, y, z),
--   perimeter x y z = |x − y| + |y − z| + |z − x|,
--
-- both valued in ℤ (the distance + ∣ a − b ∣ casts the natural absolute value
-- back to ℤ). Results:
--
--   `width-perimeter`  2 · width x y z = perimeter x y z;
--   `width-sum`        for a list of triples given by x, y, z : A → ℤ on a
--                      list of A, 2 · Σ width = Σ perimeter (sums `sumℤ`);
--   `triple-sum`       the same for a list of triples in ℤ × ℤ × ℤ;
--   `projection-sum`   the same for one triangle p, q, r in any type P and a
--                      list of projections π : P → ℤ.
--
-- Proof. Both sides are invariant under swapping two of x, y, z (each swap is
-- an instance of a commutative semigroup law for ⊔, ⊓ or +). For sorted
-- a ≤ b ≤ c the width is c − a and the three distances are b − a, c − b and
-- c − a; the first two telescope to c − a. Sorting x, y, z takes at most three
-- swaps. The list results follow by induction and distributivity.
--
-- Context. In the proof of Theorem 5.3 (§5.2, Mean width on Euclidean flats)
-- of "Euclidean geometry in the asymptotic spectrum of tensors" (OpenAI,
-- November 24, 2026 edition), the length of the projection of a triangle onto
-- a unit direction u is max − min of the three projections ⟨u, ·⟩, which the
-- paper writes as half the sum of the absolute edge projections:
-- https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Euclidean-geometry-in-the-asymptotic-spectrum-of-tensors-November-24-2026/paper.pdf#page=25
-- `width-perimeter` is the integer specialization of the real identity
-- `twice_range_of_three` (which writes min as −max of negatives):
-- https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/LinearAlgebra/SpectralBooks/TriangleWidth.lean#L35-L38
--
-- Scope. This is a finite, discrete precursor only. It contains no sphere or
-- Gaussian integration, no mean-width normalization and no real inner
-- products. For a fixed finite list of directions, `projection-sum` does not
-- give the Euclidean perimeter of the triangle; only the average over the
-- sphere (`meanWidth_triangle` in the same Lean file) does.
module Arithmetic.ProjectionWidth where

open import Level using (Level)
open import Data.Integer.Base using (ℤ; +_; _+_; _-_; _*_; _⊔_; _⊓_; ∣_∣; _≤_; 0ℤ; 1ℤ)
open import Data.Integer.Properties
  using ( ≤-total; ≤-trans; i≤j⇒i⊔j≡j; i≤j⇒i⊓j≡i; ∣-∣-≤; ∣i-j∣≡∣j-i∣
        ; +-comm; +-minus-telescope; *-identityˡ; *-distribʳ-+; *-distribˡ-+; *-zeroʳ
        ; +-commutativeSemigroup; ⊔-commutativeSemigroup; ⊓-commutativeSemigroup )
import Algebra.Properties.CommutativeSemigroup as CommutativeSemigroupProperties
open import Data.List.Base using (List; []; _∷_; foldr)
open import Data.Product.Base using (_×_; proj₁; proj₂)
open import Data.Sum.Base using (inj₁; inj₂)
open import Relation.Binary.PropositionalEquality
  using (_≡_; sym; trans; cong; cong₂; module ≡-Reasoning)

private
  module Max = CommutativeSemigroupProperties ⊔-commutativeSemigroup
  module Min = CommutativeSemigroupProperties ⊓-commutativeSemigroup
  module Sum = CommutativeSemigroupProperties +-commutativeSemigroup

  variable
    ℓ : Level

------------------------------------------------------------------------
-- Definitions

dist : ℤ → ℤ → ℤ
dist u v = + ∣ u - v ∣

width : ℤ → ℤ → ℤ → ℤ
width x y z = (x ⊔ y ⊔ z) - (x ⊓ y ⊓ z)

perimeter : ℤ → ℤ → ℤ → ℤ
perimeter x y z = dist x y + dist y z + dist z x

-- The identity at one triple.
Twice : ℤ → ℤ → ℤ → Set
Twice x y z = + 2 * width x y z ≡ perimeter x y z

------------------------------------------------------------------------
-- Invariance under swaps

dist-sym : ∀ u v → dist u v ≡ dist v u
dist-sym u v = cong +_ (∣i-j∣≡∣j-i∣ u v)

width-swap₁₂ : ∀ x y z → width y x z ≡ width x y z
width-swap₁₂ x y z = cong₂ _-_ (Max.xy∙z≈yx∙z y x z) (Min.xy∙z≈yx∙z y x z)

width-swap₂₃ : ∀ x y z → width x z y ≡ width x y z
width-swap₂₃ x y z = cong₂ _-_ (Max.xy∙z≈xz∙y x z y) (Min.xy∙z≈xz∙y x z y)

perimeter-swap₁₂ : ∀ x y z → perimeter y x z ≡ perimeter x y z
perimeter-swap₁₂ x y z =
  trans (cong₂ _+_ (cong₂ _+_ (dist-sym y x) (dist-sym x z)) (dist-sym z y))
        (Sum.xy∙z≈xz∙y (dist x y) (dist z x) (dist y z))

perimeter-swap₂₃ : ∀ x y z → perimeter x z y ≡ perimeter x y z
perimeter-swap₂₃ x y z =
  trans (cong₂ _+_ (cong₂ _+_ (dist-sym x z) (dist-sym z y)) (dist-sym y x))
        (Sum.xy∙z≈zy∙x (dist z x) (dist y z) (dist x y))

swap₁₂ : ∀ x y z → Twice x y z → Twice y x z
swap₁₂ x y z e =
  trans (cong (+ 2 *_) (width-swap₁₂ x y z)) (trans e (sym (perimeter-swap₁₂ x y z)))

swap₂₃ : ∀ x y z → Twice x y z → Twice x z y
swap₂₃ x y z e =
  trans (cong (+ 2 *_) (width-swap₂₃ x y z)) (trans e (sym (perimeter-swap₂₃ x y z)))

------------------------------------------------------------------------
-- The sorted case and the general identity

private
  twice : ∀ w → + 2 * w ≡ w + w
  twice w = trans (*-distribʳ-+ w 1ℤ 1ℤ) (cong₂ _+_ (*-identityˡ w) (*-identityˡ w))

sorted : ∀ {a b c} → a ≤ b → b ≤ c → Twice a b c
sorted {a} {b} {c} a≤b b≤c = begin
  + 2 * width a b c              ≡⟨ cong (+ 2 *_) (cong₂ _-_ top bottom) ⟩
  + 2 * (c - a)                  ≡⟨ twice (c - a) ⟩
  (c - a) + (c - a)              ≡⟨ cong (_+ (c - a)) telescope ⟨
  (b - a) + (c - b) + (c - a)    ≡⟨ cong₂ _+_ (cong₂ _+_ (∣-∣-≤ a≤b) (∣-∣-≤ b≤c)) far ⟨
  perimeter a b c                ∎
  where
  open ≡-Reasoning
  a≤c = ≤-trans a≤b b≤c
  top : a ⊔ b ⊔ c ≡ c
  top = trans (cong (_⊔ c) (i≤j⇒i⊔j≡j a≤b)) (i≤j⇒i⊔j≡j b≤c)
  bottom : a ⊓ b ⊓ c ≡ a
  bottom = trans (cong (_⊓ c) (i≤j⇒i⊓j≡i a≤b)) (i≤j⇒i⊓j≡i a≤c)
  telescope : (b - a) + (c - b) ≡ c - a
  telescope = trans (+-comm (b - a) (c - b)) (+-minus-telescope c b a)
  far : dist c a ≡ c - a
  far = trans (dist-sym c a) (∣-∣-≤ a≤c)

width-perimeter : ∀ x y z → + 2 * width x y z ≡ perimeter x y z
width-perimeter x y z with ≤-total x y | ≤-total y z | ≤-total x z
... | inj₁ x≤y | inj₁ y≤z | _        = sorted x≤y y≤z
... | inj₁ x≤y | inj₂ z≤y | inj₁ x≤z = swap₂₃ x z y (sorted x≤z z≤y)
... | inj₁ x≤y | inj₂ z≤y | inj₂ z≤x = swap₂₃ x z y (swap₁₂ z x y (sorted z≤x x≤y))
... | inj₂ y≤x | inj₁ y≤z | inj₁ x≤z = swap₁₂ y x z (sorted y≤x x≤z)
... | inj₂ y≤x | inj₁ y≤z | inj₂ z≤x = swap₁₂ y x z (swap₂₃ y z x (sorted y≤z z≤x))
... | inj₂ y≤x | inj₂ z≤y | _        = swap₁₂ y x z (swap₂₃ y z x (swap₁₂ z y x (sorted z≤y y≤x)))

------------------------------------------------------------------------
-- Finite sums

-- Sum of an integer-valued function over a list.
sumℤ : {A : Set ℓ} → (A → ℤ) → List A → ℤ
sumℤ f = foldr (λ t s → f t + s) 0ℤ

width-sum : {A : Set ℓ} (x y z : A → ℤ) (ts : List A) →
            + 2 * sumℤ (λ t → width (x t) (y t) (z t)) ts ≡ sumℤ (λ t → perimeter (x t) (y t) (z t)) ts
width-sum x y z []       = *-zeroʳ (+ 2)
width-sum x y z (t ∷ ts) =
  trans (*-distribˡ-+ (+ 2) (width (x t) (y t) (z t)) _)
        (cong₂ _+_ (width-perimeter (x t) (y t) (z t)) (width-sum x y z ts))

triple-sum : (ts : List (ℤ × ℤ × ℤ)) →
             + 2 * sumℤ (λ t → width (proj₁ t) (proj₁ (proj₂ t)) (proj₂ (proj₂ t))) ts
             ≡ sumℤ (λ t → perimeter (proj₁ t) (proj₁ (proj₂ t)) (proj₂ (proj₂ t))) ts
triple-sum = width-sum proj₁ (λ t → proj₁ (proj₂ t)) (λ t → proj₂ (proj₂ t))

projection-sum : {P : Set ℓ} (πs : List (P → ℤ)) (p q r : P) →
                 + 2 * sumℤ (λ π → width (π p) (π q) (π r)) πs ≡ sumℤ (λ π → perimeter (π p) (π q) (π r)) πs
projection-sum πs p q r = width-sum (λ π → π p) (λ π → π q) (λ π → π r) πs
