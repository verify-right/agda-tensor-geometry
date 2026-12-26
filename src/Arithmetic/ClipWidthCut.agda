{-# OPTIONS --safe --without-K #-}
-- The points of a set of sites, and site sets with the same convex hull.
--
--   sites pts X   the points pts i with i ∈ X;
--   X ≈ʰ Y        the hulls of the sites of X and of Y agree;
--   hull-add      adding sites inside the hull does not change the hull.
--
-- The polygon model of the hulls is Arithmetic.PlanarModelNE.
module Arithmetic.ClipWidthCut where

open import Arithmetic.ConvexCalculus
open import Arithmetic.ConvexSplit using (Point)
open import Arithmetic.WalkTelescope using (QPlane)
open import Data.Fin.Base using (Fin)
open import Data.Fin.Subset using (Subset; _∈_; _∪_)
open import Data.Fin.Subset.Properties using (x∈p∪q⁺; x∈p∪q⁻)
open import Data.Nat.Base using (ℕ)
open import Data.Product.Base using (_×_; _,_; ∃)
open import Data.Sum.Base using (inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

open Calc QPlane using (Conv; gen; conv-mono; conv-idem)

module _ {n : ℕ} (pts : Fin n → Point) where
  private Mask = Subset n

  -- The points of the sites in X.
  sites : Mask → Point → Set
  sites X x = ∃ λ i → i ∈ X × pts i ≡ x

  -- Site sets with equal hulls.
  _≈ʰ_ : Mask → Mask → Set
  X ≈ʰ Y = (∀ {x} → Conv (sites X) x → Conv (sites Y) x) × (∀ {x} → Conv (sites Y) x → Conv (sites X) x)

  -- Adding sites inside the hull does not change the hull.
  hull-add : ∀ (Z C : Mask) → (∀ {z} → z ∈ C → Conv (sites Z) (pts z)) → (Z ∪ C) ≈ʰ Z
  hull-add Z C inside = to , from
    where
    ⊆ : ∀ {x} → sites (Z ∪ C) x → Conv (sites Z) x
    ⊆ (i , m , refl) with x∈p∪q⁻ Z C m
    ... | inj₁ mZ = gen (i , mZ , refl)
    ... | inj₂ mC = inside mC
    to : ∀ {x} → Conv (sites (Z ∪ C)) x → Conv (sites Z) x
    to c = conv-idem (conv-mono ⊆ c)
    from : ∀ {x} → Conv (sites Z) x → Conv (sites (Z ∪ C)) x
    from = conv-mono (λ { (i , m , e) → i , x∈p∪q⁺ (inj₁ m) , e })
