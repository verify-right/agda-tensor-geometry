{-# OPTIONS --safe --without-K #-}
-- The points located by the closed sides of a cut.
--
-- Let pts : Vec Point n be site positions, s : Point → Sign a sign function and
-- ss = map s pts. A site i of Z ∩ H⁺ ss has side⁺ (s (pts i)) = inside, so the points
-- located by the closed sides of Arithmetic.CutMasks depend only on the points located by Z and C:
--
--   points (closedSide⁺ ss Z C) = (points Z with side⁺ (s p) = inside) ∪ points C,
--   points (closedSide⁻ ss Z C) = (points Z with side⁻ (s p) = inside) ∪ points C,
--   points (Z ∪ C)              = points Z ∪ points C.
module Arithmetic.MaskSites where

open import Arithmetic.ClipWidthCut using (sites)
open import Arithmetic.ConvexSplit using (Point)
open import Arithmetic.CutMasks using (Sign; side⁺; side⁻; H⁺; H⁻; closedSide⁺; closedSide⁻)
open import Data.Fin.Subset using (Subset; Side; inside; _∈_; _∪_; _∩_)
open import Data.Fin.Subset.Properties using (x∈p∪q⁺; x∈p∪q⁻; x∈p∩q⁺; x∈p∩q⁻)
open import Data.Nat.Base using (ℕ)
open import Data.Product.Base using (_×_; _,_)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Vec.Base using (Vec; lookup; map)
import Data.Vec.Properties as VP
open import Relation.Binary.PropositionalEquality using (_≡_; refl; trans; sym; cong)

module _ {n : ℕ} (pts : Vec Point n) where
  private P = lookup pts

  sites-∪⁻ : ∀ {A B p} → sites P (A ∪ B) p → sites P A p ⊎ sites P B p
  sites-∪⁻ (i , m , e) with x∈p∪q⁻ _ _ m
  ... | inj₁ a = inj₁ (i , a , e)
  ... | inj₂ b = inj₂ (i , b , e)

  sites-∪⁺ : ∀ {A B p} → sites P A p ⊎ sites P B p → sites P (A ∪ B) p
  sites-∪⁺ (inj₁ (i , a , e)) = i , x∈p∪q⁺ (inj₁ a) , e
  sites-∪⁺ (inj₂ (i , b , e)) = i , x∈p∪q⁺ (inj₂ b) , e

  module Closed (s : Point → Sign) (f : Sign → Side) where
    private ss = map s pts

    H-in : ∀ {i} → i ∈ map f ss → f (s (P i)) ≡ inside
    H-in {i} m = trans (cong f (sym (VP.lookup-map i s pts))) (trans (sym (VP.lookup-map i f ss)) (VP.[]=⇒lookup m))

    H-out : ∀ {i} → f (s (P i)) ≡ inside → i ∈ map f ss
    H-out {i} e = VP.lookup⇒[]= i (map f ss) (trans (VP.lookup-map i f ss) (trans (cong f (VP.lookup-map i s pts)) e))

    sites-∩⁻ : ∀ {Z p} → sites P (Z ∩ map f ss) p → sites P Z p × f (s p) ≡ inside
    sites-∩⁻ {p = p} (i , m , refl) with x∈p∩q⁻ _ _ m
    ... | mz , mh = (i , mz , refl) , H-in mh

    sites-∩⁺ : ∀ {Z p} → sites P Z p × f (s p) ≡ inside → sites P (Z ∩ map f ss) p
    sites-∩⁺ ((i , mz , refl) , e) = i , x∈p∩q⁺ (mz , H-out e) , refl

    -- The points of a closed side.
    sites-closed⁻ : ∀ {Z C p} → sites P ((Z ∩ map f ss) ∪ C) p → (sites P Z p × f (s p) ≡ inside) ⊎ sites P C p
    sites-closed⁻ h with sites-∪⁻ h
    ... | inj₁ a = inj₁ (sites-∩⁻ a)
    ... | inj₂ c = inj₂ c

    sites-closed⁺ : ∀ {Z C p} → (sites P Z p × f (s p) ≡ inside) ⊎ sites P C p → sites P ((Z ∩ map f ss) ∪ C) p
    sites-closed⁺ (inj₁ a) = sites-∪⁺ (inj₁ (sites-∩⁺ a))
    sites-closed⁺ (inj₂ c) = sites-∪⁺ (inj₂ c)
