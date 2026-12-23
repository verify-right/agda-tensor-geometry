{-# OPTIONS --safe --without-K #-}
-- Extremes of a rational function over a nonempty set of sites.
--
-- Eto, The Integers We Thought We Knew, Lemma A.9: the seam extremes
-- e₁, e₂ of the collinear seam K are the minimum and maximum of a linear
-- functional along K. Here f : Fin n → ℚ is arbitrary; `extremes` returns
-- a minimiser lo and a maximiser hi of f over S, found by a left fold over
-- the members of S (no sorting; only the total order of ℚ).
--
--   extremes   S nonempty ⇒ lo, hi ∈ S with f lo ≤ f k ≤ f hi for k ∈ S.
--   extremeMask  the mask {lo, hi}, of size ≤ 2.
module Arithmetic.SeamExtremes where

open import Data.Fin.Base using (Fin)
open import Data.Fin.Subset using (Subset; _∈_; Nonempty; ⁅_⁆; _∪_; ∣_∣; _⊆_)
open import Data.Fin.Subset.Properties using (_∈?_; x∈⁅x⁆; x∈p∪q⁺; x∈p∪q⁻; x∈⁅y⁆⇒x≡y)
open import Data.List.Base using (List; []; _∷_; filter; allFin)
open import Data.List.Membership.Propositional using () renaming (_∈_ to _∈ˡ_)
open import Data.List.Membership.Propositional.Properties using (∈-filter⁺; ∈-filter⁻; ∈-allFin)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Nat.Base using (ℕ; _≤_)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Rational.Base using (ℚ) renaming (_≤_ to _≤ℚ_)
import Data.Rational.Properties as Q
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Arithmetic.CutTreeMeasure using (size-pair)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; subst; sym)
open import Relation.Nullary.Decidable using (does; yes; no)

module _ {n : ℕ} where
  members : Subset n → List (Fin n)
  members S = filter (_∈? S) (allFin n)

  members-∈ : ∀ {S k} → k ∈ S → k ∈ˡ members S
  members-∈ {S} {k} k∈ = ∈-filter⁺ (_∈? S) (∈-allFin k) k∈

  members-sound : ∀ {S : Subset n} k → k ∈ˡ members S → k ∈ S
  members-sound {S} k m = proj₂ (∈-filter⁻ (_∈? S) {xs = allFin n} m)


  -- The mask {lo, hi}.
  extremeMask : Fin n → Fin n → Subset n
  extremeMask lo hi = ⁅ lo ⁆ ∪ ⁅ hi ⁆

  extremeMask≤2 : ∀ lo hi → ∣ extremeMask lo hi ∣ ≤ 2
  extremeMask≤2 = size-pair

  extremeMask-⊆ : ∀ {S lo hi} → lo ∈ S → hi ∈ S → extremeMask lo hi ⊆ S
  extremeMask-⊆ {S} {lo} {hi} lo∈ hi∈ {k} k∈ with x∈p∪q⁻ ⁅ lo ⁆ ⁅ hi ⁆ k∈
  ... | inj₁ m = subst (_∈ S) (sym (x∈⁅y⁆⇒x≡y lo m)) lo∈
  ... | inj₂ m = subst (_∈ S) (sym (x∈⁅y⁆⇒x≡y hi m)) hi∈

module _ {n : ℕ} (f : Fin n → ℚ) where

  Ext : Fin n → List (Fin n) → Set
  Ext x xs = Σ (Fin n) λ lo → Σ (Fin n) λ hi →
    lo ∈ˡ (x ∷ xs) × hi ∈ˡ (x ∷ xs) ×
    (∀ k → k ∈ˡ (x ∷ xs) → f lo ≤ℚ f k × f k ≤ℚ f hi)

  ext-list : ∀ x xs → Ext x xs
  ext-list x [] = x , x , here refl , here refl , λ { k (here refl) → Q.≤-refl , Q.≤-refl }
  ext-list x (y ∷ xs) with ext-list x xs
  ... | lo , hi , lo∈ , hi∈ , bnd = pick (Q.≤-total (f lo) (f y)) (Q.≤-total (f y) (f hi))
    where
    up : ∀ {a} → a ∈ˡ (x ∷ xs) → a ∈ˡ (x ∷ y ∷ xs)
    up (here e) = here e
    up (there m) = there (there m)

    down : ∀ {k} → k ∈ˡ (x ∷ y ∷ xs) → k ≡ y ⊎ k ∈ˡ (x ∷ xs)
    down (here e) = inj₂ (here e)
    down (there (here e)) = inj₁ e
    down (there (there m)) = inj₂ (there m)

    pick : (f lo ≤ℚ f y ⊎ f y ≤ℚ f lo) → (f y ≤ℚ f hi ⊎ f hi ≤ℚ f y) → Ext x (y ∷ xs)
    pick (inj₁ lo≤y) (inj₁ y≤hi) = lo , hi , up lo∈ , up hi∈ , λ k m → case (down m)
      where
      case : ∀ {k} → k ≡ y ⊎ k ∈ˡ (x ∷ xs) → f lo ≤ℚ f k × f k ≤ℚ f hi
      case (inj₁ refl) = lo≤y , y≤hi
      case (inj₂ m) = bnd _ m
    pick (inj₁ lo≤y) (inj₂ hi≤y) = lo , y , up lo∈ , there (here refl) , λ k m → case (down m)
      where
      case : ∀ {k} → k ≡ y ⊎ k ∈ˡ (x ∷ xs) → f lo ≤ℚ f k × f k ≤ℚ f y
      case (inj₁ refl) = lo≤y , Q.≤-refl
      case (inj₂ m) = proj₁ (bnd _ m) , Q.≤-trans (proj₂ (bnd _ m)) hi≤y
    pick (inj₂ y≤lo) (inj₁ y≤hi) = y , hi , there (here refl) , up hi∈ , λ k m → case (down m)
      where
      case : ∀ {k} → k ≡ y ⊎ k ∈ˡ (x ∷ xs) → f y ≤ℚ f k × f k ≤ℚ f hi
      case (inj₁ refl) = Q.≤-refl , y≤hi
      case (inj₂ m) = Q.≤-trans y≤lo (proj₁ (bnd _ m)) , proj₂ (bnd _ m)
    pick (inj₂ y≤lo) (inj₂ hi≤y) = y , y , there (here refl) , there (here refl) , λ k m → case (down m)
      where
      case : ∀ {k} → k ≡ y ⊎ k ∈ˡ (x ∷ xs) → f y ≤ℚ f k × f k ≤ℚ f y
      case (inj₁ refl) = Q.≤-refl , Q.≤-refl
      case (inj₂ m) = Q.≤-trans y≤lo (proj₁ (bnd _ m)) , Q.≤-trans (proj₂ (bnd _ m)) hi≤y

  ext-nonempty : ∀ (L : List (Fin n)) {x} → x ∈ˡ L →
    Σ (Fin n) λ lo → Σ (Fin n) λ hi → lo ∈ˡ L × hi ∈ˡ L × (∀ k → k ∈ˡ L → f lo ≤ℚ f k × f k ≤ℚ f hi)
  ext-nonempty [] ()
  ext-nonempty (y ∷ ys) _ = ext-list y ys

  extremes : ∀ S → Nonempty S →
    Σ (Fin n) λ lo → Σ (Fin n) λ hi → lo ∈ S × hi ∈ S × (∀ {k} → k ∈ S → f lo ≤ℚ f k × f k ≤ℚ f hi)
  extremes S (x , x∈) with ext-nonempty (members S) (members-∈ x∈)
  ... | lo , hi , lo∈ , hi∈ , bnd =
    lo , hi , members-sound lo lo∈ , members-sound hi hi∈ , λ k∈ → bnd _ (members-∈ k∈)

