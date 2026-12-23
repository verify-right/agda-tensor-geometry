{-# OPTIONS --safe --without-K #-}
-- CutData of the crossings (Arithmetic.CutDataCrossings.cutData-of-crossings), on a universe of points.
--
-- cutData-of-crossings lives on the sites pts₀ ++ [x₁, x₂] with the masks Z ++ ∅ and the seam mask.
-- Let pts be any site vector, L a list covered by pts, and E = [x₁, x₂] covered by pts, with the
-- points of L those of Z and the crossings:
--   Z ⊆ L    every point located by Z is in L,
--   L ⊆ Z ∪ E every point of L is located by Z or is x₁ or x₂.
-- Then the closed sides of the cut of maskOf pts L with seam maskOf pts E locate the same points
-- as the closed sides of the original cut, so CutData transfers (Arithmetic.CutDataTransport).
module Arithmetic.CutDataOnUniverse where

open import Arithmetic.ClipWidthCut using (sites)
open import Arithmetic.ConvexSplit using (Point)
open import Arithmetic.CutData using (CutData)
open import Arithmetic.CutDataTransport using (CutData-≈)
open import Arithmetic.CutMasks using (Sign; side⁺; side⁻; closedSide⁺; closedSide⁻)
open import Arithmetic.CutSeamSites using (Located; seam-mask)
import Arithmetic.CutSitesExtend as CSE
import Arithmetic.MaskSites as MS
open import Arithmetic.PointCutFlatten using (Covers)
open import Arithmetic.PointUniverse using (maskOf; located⇒∈; ∈⇒located)
open import Data.Fin.Subset using (Subset; Side; inside; outside; _∪_; _∩_)
open import Data.List.Base using (List; []; _∷_)
open import Data.List.Membership.Propositional using () renaming (_∈_ to _∈ˡ_)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Nat.Base using (ℕ; _+_)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Vec.Base using (Vec; lookup; _++_; replicate; map)
import Data.Vec.Base as V
import Data.Vec.Properties as VP
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; subst)

module _ {n N : ℕ} (pts₀ : Vec Point n) (x₁ x₂ : Point) (Z : Subset n) (s : Point → Sign)
  (pts : Vec Point N) (L : List Point) (covL : Covers pts L) (covE : Covers pts (x₁ ∷ x₂ ∷ []))
  (Z⊆L : ∀ {p} → sites (lookup pts₀) Z p → p ∈ˡ L)
  (L⊆Z : ∀ {p} → p ∈ˡ L → sites (lookup pts₀) Z p ⊎ (p ≡ x₁ ⊎ p ≡ x₂)) where

  private
    qs : List Point
    qs = x₁ ∷ x₂ ∷ []
    qsV : Vec Point 2
    qsV = x₁ V.∷ x₂ V.∷ V.[]
    Cross : Point → Set
    Cross p = p ≡ x₁ ⊎ p ≡ x₂

    toL : ∀ {S p} → sites (lookup pts) S p → Located pts S p
    toL (i , m , e) = i , VP.[]=⇒lookup m , e

    fromL : ∀ {S p} → Located pts S p → sites (lookup pts) S p
    fromL {S} (i , m , e) = i , VP.lookup⇒[]= i S m , e

    -- The points of maskOf pts L.
    mask⁻ : ∀ {A p} → sites (lookup pts) (maskOf pts A) p → p ∈ˡ A
    mask⁻ h = located⇒∈ pts (toL h)

    mask⁺ : ∀ {A p} → Covers pts A → p ∈ˡ A → sites (lookup pts) (maskOf pts A) p
    mask⁺ cov m with cov m
    ... | i , e = fromL (∈⇒located pts m i e)

    E⁻ : ∀ {p} → p ∈ˡ qs → Cross p
    E⁻ (here e) = inj₁ e
    E⁻ (there (here e)) = inj₂ e

    E⁺ : ∀ {p} → Cross p → p ∈ˡ qs
    E⁺ (inj₁ e) = here e
    E⁺ (inj₂ e) = there (here e)

    Cross⊆L : ∀ {p} → Cross p → p ∈ˡ L ⊎ Cross p
    Cross⊆L c = inj₂ c

    -- The target side: from the abstract description to the closed side of maskOf pts L, maskOf pts qs.
    module Tgt (f : Sign → Side) where
      private module T = MS.Closed pts s f
      into : ∀ {p} → (sites (lookup pts₀) Z p × f (s p) ≡ inside) ⊎ Cross p →
        sites (lookup pts) ((maskOf pts L ∩ map f (map s pts)) ∪ maskOf pts qs) p
      into (inj₁ (a , e)) = T.sites-closed⁺ (inj₁ (mask⁺ covL (Z⊆L a) , e))
      into (inj₂ c) = T.sites-closed⁺ (inj₂ (mask⁺ covE (E⁺ c)))

      out : ∀ {p} → sites (lookup pts) ((maskOf pts L ∩ map f (map s pts)) ∪ maskOf pts qs) p →
        (sites (lookup pts₀) Z p × f (s p) ≡ inside) ⊎ Cross p
      out h with T.sites-closed⁻ h
      ... | inj₂ c = inj₂ (E⁻ (mask⁻ c))
      ... | inj₁ (a , e) with L⊆Z (mask⁻ a)
      ...   | inj₁ z = inj₁ (z , e)
      ...   | inj₂ c = inj₂ c

    intoZc : ∀ {p} → sites (lookup pts₀) Z p ⊎ Cross p → sites (lookup pts) (maskOf pts L ∪ maskOf pts qs) p
    intoZc (inj₁ a) = MS.sites-∪⁺ pts (inj₁ (mask⁺ covL (Z⊆L a)))
    intoZc (inj₂ c) = MS.sites-∪⁺ pts (inj₂ (mask⁺ covE (E⁺ c)))

    outZc : ∀ {p} → sites (lookup pts) (maskOf pts L ∪ maskOf pts qs) p → sites (lookup pts₀) Z p ⊎ Cross p
    outZc h with MS.sites-∪⁻ pts h
    ... | inj₂ c = inj₂ (E⁻ (mask⁻ c))
    ... | inj₁ a = L⊆Z (mask⁻ a)

  -- CutData of the closed sides on the universe pts.
  cutData-on : ∀ {K′ : Subset (n + 2)} {K : Subset N} {ch ch′ : Point} →
    CutData (lookup (pts₀ ++ qsV))
      (closedSide⁺ (map s (pts₀ ++ qsV)) (Z ++ replicate 2 outside) (seam-mask pts₀ qsV))
      (closedSide⁻ (map s (pts₀ ++ qsV)) (Z ++ replicate 2 outside) (seam-mask pts₀ qsV))
      ((Z ++ replicate 2 outside) ∪ seam-mask pts₀ qsV) K′ ch →
    ch ≡ ch′ →
    CutData (lookup pts)
      (closedSide⁺ (map s pts) (maskOf pts L) (maskOf pts qs))
      (closedSide⁻ (map s pts) (maskOf pts L) (maskOf pts qs))
      (maskOf pts L ∪ maskOf pts qs) K ch′
  cutData-on {K′} {K} cd e = CutData-≈
    {Z⁺′ = closedSide⁺ (map s pts) (maskOf pts L) (maskOf pts qs)}
    {Z⁻′ = closedSide⁻ (map s pts) (maskOf pts L) (maskOf pts qs)}
    {Zc′ = maskOf pts L ∪ maskOf pts qs} {K′ = K}
    (λ h → Tgt.into side⁺ (CSE.Closed.elim pts₀ x₁ x₂ Z s side⁺ h))
    (λ h → CSE.Closed.intro pts₀ x₁ x₂ Z s side⁺ (Tgt.out side⁺ h))
    (λ h → Tgt.into side⁻ (CSE.Closed.elim pts₀ x₁ x₂ Z s side⁻ h))
    (λ h → CSE.Closed.intro pts₀ x₁ x₂ Z s side⁻ (Tgt.out side⁻ h))
    (λ h → intoZc (CSE.sites-Zc⁻ pts₀ x₁ x₂ Z s h))
    (λ h → CSE.sites-Zc⁺ pts₀ x₁ x₂ Z s (outZc h))
    e cd
