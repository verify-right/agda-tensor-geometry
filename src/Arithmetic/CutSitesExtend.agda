{-# OPTIONS --safe --without-K #-}
-- The points located by the masks of a cut after adjoining two crossings to the sites.
--
-- Sites pts, two new points qs = x₁ ∷ x₂ ∷ [] appended (pts ++ qs), the mask Z ++ ∅ of the
-- old sites and the mask C of the new sites (Arithmetic.CutSeamSites.seam-mask). With the signs
-- ss = map s (pts ++ qs), the closed sides of Arithmetic.CutMasks locate
--   (points of Z with side⁺ (s p) = inside) ∪ {x₁, x₂},   and similarly for side⁻,
--   points of Z ∪ {x₁, x₂}                                  for Z ∪ C.
-- Instantiated by Arithmetic.CutDataCrossings.cutData-of-crossings (pts′ = pts ++ qs).
module Arithmetic.CutSitesExtend where

open import Arithmetic.ClipWidthCut using (sites)
open import Arithmetic.ConvexSplit using (Point)
open import Arithmetic.CutMasks using (Sign; side⁺; side⁻; closedSide⁺; closedSide⁻)
open import Arithmetic.CutSeamSites using (Located; seam-mask; located-keep; located-keep⁻¹; located-seam; located-seam⁻¹)
import Arithmetic.MaskSites as MS
open import Data.Fin.Base using (Fin)
import Data.Fin.Base as Fin
open import Data.Fin.Subset using (Subset; Side; inside; outside; _∪_; _∩_)
open import Data.Nat.Base using (ℕ; _+_)
open import Data.Product.Base using (_×_; _,_; ∃)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Vec.Base using (Vec; _∷_; []; lookup; _++_; replicate; map)
import Data.Vec.Properties as VP
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym)

module _ {n : ℕ} (pts : Vec Point n) (x₁ x₂ : Point) (Z : Subset n) (s : Point → Sign) where
  private
    qs = x₁ ∷ x₂ ∷ []
    pts′ = pts ++ qs
    Z′ : Subset (n + 2)
    Z′ = Z ++ replicate 2 outside
    C′ : Subset (n + 2)
    C′ = seam-mask pts qs
    Cross : Point → Set
    Cross p = p ≡ x₁ ⊎ p ≡ x₂

    toL : ∀ {m} (Q : Vec Point m) (S : Subset m) {p} → sites (lookup Q) S p → Located Q S p
    toL Q S (i , mem , e) = i , VP.[]=⇒lookup mem , e

    fromL : ∀ {m} (Q : Vec Point m) (S : Subset m) {p} → Located Q S p → sites (lookup Q) S p
    fromL Q S (i , mem , e) = i , VP.lookup⇒[]= i S mem , e

  keep : ∀ {p} → sites (lookup pts) Z p → sites (lookup pts′) Z′ p
  keep s = fromL pts′ Z′ (located-keep pts qs {S = Z} (toL pts Z s))

  unkeep : ∀ {p} → sites (lookup pts′) Z′ p → sites (lookup pts) Z p
  unkeep s = fromL pts Z (located-keep⁻¹ pts qs {S = Z} (toL pts′ Z′ s))

  sitesC⁻ : ∀ {p} → sites (lookup pts′) C′ p → Cross p
  sitesC⁻ (i , m , e) = go (located-seam⁻¹ pts qs (i , VP.[]=⇒lookup m , e))
    where
    go : ∀ {p} → (∃ λ j → lookup qs j ≡ p) → Cross p
    go (Fin.zero , e) = inj₁ (sym e)
    go (Fin.suc Fin.zero , e) = inj₂ (sym e)

  sitesC⁺ : ∀ {p} → Cross p → sites (lookup pts′) C′ p
  sitesC⁺ (inj₁ refl) = fromL pts′ C′ (located-seam pts qs Fin.zero)
  sitesC⁺ (inj₂ refl) = fromL pts′ C′ (located-seam pts qs (Fin.suc Fin.zero))

  sites-Zc⁻ : ∀ {p} → sites (lookup pts′) (Z′ ∪ C′) p → sites (lookup pts) Z p ⊎ Cross p
  sites-Zc⁻ h with MS.sites-∪⁻ pts′ h
  ... | inj₁ a = inj₁ (unkeep a)
  ... | inj₂ b = inj₂ (sitesC⁻ b)

  sites-Zc⁺ : ∀ {p} → sites (lookup pts) Z p ⊎ Cross p → sites (lookup pts′) (Z′ ∪ C′) p
  sites-Zc⁺ (inj₁ a) = MS.sites-∪⁺ pts′ (inj₁ (keep a))
  sites-Zc⁺ (inj₂ b) = MS.sites-∪⁺ pts′ (inj₂ (sitesC⁺ b))

  module Closed (f : Sign → Side) where
    private module CS = MS.Closed pts′ s f

    elim : ∀ {p} → sites (lookup pts′) ((Z′ ∩ map f (map s pts′)) ∪ C′) p →
      (sites (lookup pts) Z p × f (s p) ≡ inside) ⊎ Cross p
    elim h with CS.sites-closed⁻ h
    ... | inj₁ (a , e) = inj₁ (unkeep a , e)
    ... | inj₂ b = inj₂ (sitesC⁻ b)

    intro : ∀ {p} → (sites (lookup pts) Z p × f (s p) ≡ inside) ⊎ Cross p →
      sites (lookup pts′) ((Z′ ∩ map f (map s pts′)) ∪ C′) p
    intro (inj₁ (a , e)) = CS.sites-closed⁺ (inj₁ (keep a , e))
    intro (inj₂ b) = CS.sites-closed⁺ (inj₂ (sitesC⁺ b))
