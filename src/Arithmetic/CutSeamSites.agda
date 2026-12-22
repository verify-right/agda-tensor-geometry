{-# OPTIONS --safe --without-K #-}
-- Seam points as sites of a finite site list.
--
-- Eto, The Integers We Thought We Knew, Theorem A.6(c) and Lemma A.8:
-- https://hexagonmath.org/pdf/2612.04265v1#page=45
-- Arithmetic.CutMasks and Arithmetic.CutExcess work with masks on an
-- abstract site set Fin n. Arithmetic.CutGeometry produces points of ℚ².
-- Given positions `pts : Vec Point n` and a list `qs : Vec Point k` of seam
-- points, this module extends the site set to Fin (n + k) and shows
--
--   * a point lies in a mask S of the old sites iff it lies in the
--     extended mask S ++ ∅ (`located-keep`, `located-keep⁻¹`);
--   * the seam mask ∅ ++ ⊤ of the new sites locates exactly the points
--     of qs (`located-seam`, `located-seam⁻¹`);
--   * the extended sign vector assigns 0s to every new site when f
--     vanishes on qs (`seam-signs`).
--
-- A mask S locates p when some site of S has position p. No coordinates of
-- sites are assumed to be distinct.
module Arithmetic.CutSeamSites where

open import Arithmetic.ConvexSplit using (Point)
open import Arithmetic.ProjectionBlend using (AffineForm)
open import Arithmetic.CutMasks using (Sign; ⊕; 0s; ⊖)
open import Data.Fin.Base using (Fin; zero; suc; _↑ˡ_; _↑ʳ_; splitAt)
import Data.Fin.Properties as F
open import Data.Fin.Subset using (Subset; inside; outside)
open import Data.Nat.Base using (ℕ; _+_)
open import Data.Product.Base using (_×_; _,_; ∃)
open import Data.Rational.Base using (ℚ; 0ℚ; _<_)
import Data.Rational.Properties as Q
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Vec.Base using (Vec; []; _∷_; lookup; _++_; replicate; map)
import Data.Vec.Properties as V
open import Relation.Binary.Definitions using (tri<; tri≈; tri>)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; trans; sym; cong; cong₂)
open import Data.Empty using (⊥; ⊥-elim)

Located : ∀ {n} → Vec Point n → Subset n → Point → Set
Located pts S p = ∃ λ i → lookup S i ≡ inside × lookup pts i ≡ p

module _ {n k : ℕ} (pts : Vec Point n) (qs : Vec Point k) where

  -- Old sites keep their positions and memberships.
  located-keep : ∀ {S p} → Located pts S p →
    Located (pts ++ qs) (S ++ replicate k outside) p
  located-keep {S} (i , in-S , at-p) =
    i ↑ˡ k , trans (V.lookup-++ˡ S _ i) in-S , trans (V.lookup-++ˡ pts qs i) at-p

  -- Conversely, a site of the extended mask is old: the new sites are
  -- outside S ++ ∅.
  located-keep⁻¹ : ∀ {S p} → Located (pts ++ qs) (S ++ replicate k outside) p →
    Located pts S p
  located-keep⁻¹ {S} {p} (i , in-ext , at-p) with splitAt n i in eq
  ... | inj₁ j = j , trans (sym (V.lookup-++ˡ S _ j)) (trans (cong (lookup (S ++ replicate k outside)) (F.splitAt⁻¹-↑ˡ eq)) in-ext)
                   , trans (sym (V.lookup-++ˡ pts qs j)) (trans (cong (lookup (pts ++ qs)) (F.splitAt⁻¹-↑ˡ eq)) at-p)
  ... | inj₂ j with F.splitAt⁻¹-↑ʳ eq
  ...   | refl = ⊥-elim (outside≢inside
            (trans (sym (trans (V.lookup-++ʳ S (replicate k outside) j) (V.lookup-replicate j outside))) in-ext))
    where
    outside≢inside : outside ≡ inside → ⊥
    outside≢inside ()

  -- The seam mask ∅ ++ ⊤ locates exactly the new points.
  seam-mask : Subset (n + k)
  seam-mask = replicate n outside ++ replicate k inside

  located-seam : ∀ j → Located (pts ++ qs) seam-mask (lookup qs j)
  located-seam j = n ↑ʳ j
    , trans (V.lookup-++ʳ (replicate n outside) (replicate k inside) j) (V.lookup-replicate j inside)
    , V.lookup-++ʳ pts qs j

  located-seam⁻¹ : ∀ {p} → Located (pts ++ qs) seam-mask p → ∃ λ j → lookup qs j ≡ p
  located-seam⁻¹ {p} (i , in-seam , at-p) with splitAt n i in eq
  ... | inj₂ j = j , trans (sym (V.lookup-++ʳ pts qs j)) (trans (cong (lookup (pts ++ qs)) (F.splitAt⁻¹-↑ʳ eq)) at-p)
  ... | inj₁ j with F.splitAt⁻¹-↑ˡ eq
  ...   | refl = ⊥-elim (outside≢inside
            (trans (sym (trans (V.lookup-++ˡ (replicate n outside) (replicate k inside) j) (V.lookup-replicate j outside))) in-seam))
    where
    outside≢inside : outside ≡ inside → ⊥
    outside≢inside ()

-- Sign of an affine form at a point.
signOf : AffineForm → Point → Sign
signOf f x with Q.<-cmp 0ℚ (AffineForm.eval f x)
... | tri< _ _ _ = ⊕
... | tri≈ _ _ _ = 0s
... | tri> _ _ _ = ⊖

signOf-zero : ∀ f x → AffineForm.eval f x ≡ 0ℚ → signOf f x ≡ 0s
signOf-zero f x eq with Q.<-cmp 0ℚ (AffineForm.eval f x)
... | tri< lt _ _ = ⊥-elim (Q.<-irrefl (sym eq) lt)
... | tri≈ _ _ _ = refl
... | tri> _ _ gt = ⊥-elim (Q.<-irrefl eq gt)

-- Signs of the extended site list: old signs, then 0s at each seam point
-- on the line f = 0.
seam-signs : ∀ {n k} (f : AffineForm) (pts : Vec Point n) (qs : Vec Point k) →
  (∀ j → AffineForm.eval f (lookup qs j) ≡ 0ℚ) →
  map (signOf f) (pts ++ qs) ≡ map (signOf f) pts ++ replicate k 0s
seam-signs f [] qs on = zeros qs on
  where
  zeros : ∀ {k} (qs : Vec Point k) → (∀ j → AffineForm.eval f (lookup qs j) ≡ 0ℚ) →
    map (signOf f) qs ≡ replicate k 0s
  zeros []       _  = refl
  zeros (q ∷ qs) on = cong₂ _∷_ (signOf-zero f q (on zero)) (zeros qs (λ j → on (suc j)))
seam-signs f (p ∷ pts) qs on = cong (signOf f p ∷_) (seam-signs f pts qs on)
