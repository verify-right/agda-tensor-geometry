{-# OPTIONS --safe --without-K #-}
-- The hull of the sites on one side of a line, from the hull of all sites.
--
-- Let Sall be the sites, Vp the vertices of their convex hull, and Skeep ⊆ Sall
-- the sites in the closed half-plane c ≤ ⟨u,·⟩. Let x₁, x₂ be points of Conv Skeep
-- such that every chord of Conv Vp meets the line ⟨u,·⟩ = c in conv {x₁, x₂}.
-- Let G be the generators of the clipped hull: points of Vp in the half-plane,
-- and x₁, x₂.
--
-- Theorem `side-hull`. Conv Skeep = Conv G.
--
-- Proof. Both inclusions are instances of Arithmetic.ClipConvGen.clip-gen:
-- Conv Skeep ⊆ Conv G from the clipping of Conv Vp, and
-- Conv G ⊆ Conv Skeep from the clipping of Conv Sall.
module Arithmetic.ClipSideCore where

open import Arithmetic.ClipConvGen using (clip-gen)
open import Arithmetic.ConvexCalculus using (module Calc)
open import Arithmetic.ConvexSplit using (Point; add; scale)
open import Arithmetic.ProjectionChain using (Vec; dot)
open import Arithmetic.WalkTelescope using (QPlane)
open import Data.Product.Base using (_×_; _,_; ∃; proj₁; proj₂)
open import Data.Rational.Base using (ℚ; 1ℚ; _+_; _≤_; _<_; 0ℚ)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; subst)

open Calc QPlane using (Conv; gen; conv-mono; conv-idem; conv-mix)

module _ (u : Vec) (c : ℚ) (x₁ x₂ : Point) (Sall Skeep Vp G : Point → Set)
  -- every site is in the hull of the vertices, and conversely
  (whole⁺ : ∀ {p} → Sall p → Conv Vp p) (whole⁻ : ∀ {p} → Vp p → Conv Sall p)
  -- Skeep = the sites in the half-plane
  (keep : ∀ {p} → Sall p → c ≤ dot u p → Skeep p) (kept : ∀ {p} → Skeep p → Sall p × c ≤ dot u p)
  -- every chord of the hull of the vertices meets the line in conv {x₁, x₂}
  (chord : ∀ {a b σ τ} → Conv Vp a → Conv Vp b → 0ℚ ≤ σ → 0ℚ ≤ τ → σ + τ ≡ 1ℚ →
    dot u (add (scale σ a) (scale τ b)) ≡ c →
    ∃ λ α → ∃ λ β → 0ℚ ≤ α × 0ℚ ≤ β × α + β ≡ 1ℚ × add (scale σ a) (scale τ b) ≡ add (scale α x₁) (scale β x₂))
  (cx₁ : Conv Skeep x₁) (cx₂ : Conv Skeep x₂)
  -- G
  (Vgen : ∀ {p} → Vp p → c ≤ dot u p → Conv G p)
  (Gcases : ∀ {p} → G p → (Vp p × c ≤ dot u p) ⊎ (p ≡ x₁ ⊎ p ≡ x₂))
  (Gx₁ : G x₁) (Gx₂ : G x₂) where

  private
    -- a point of the segment [x₁,x₂] lies in Conv Skeep
    seg : ∀ {z α β} → 0ℚ ≤ α → 0ℚ ≤ β → α + β ≡ 1ℚ → z ≡ add (scale α x₁) (scale β x₂) → Conv Skeep z
    seg nα nβ s refl = conv-mix _ _ nα nβ s cx₁ cx₂

    seg′ : ∀ {z α β} → 0ℚ ≤ α → 0ℚ ≤ β → α + β ≡ 1ℚ → z ≡ add (scale α x₁) (scale β x₂) → Conv G z
    seg′ nα nβ s refl = conv-mix _ _ nα nβ s (gen Gx₁) (gen Gx₂)

  side⊆ : ∀ {x} → Conv Skeep x → Conv G x
  side⊆ cx = conv-idem (conv-mono f cx)
    where
    f : ∀ {p} → Skeep p → Conv G p
    f {p} k with kept k
    ... | sp , ge = clip-gen u c {Vp} {G} (λ v g → Vgen v g)
        (λ {a} {b} {σ} {τ} va vb _ _ nσ nτ s l → fin (chord (gen va) (gen vb) nσ nτ s l))
        (whole⁺ sp) ge
      where
      fin : ∀ {z} → (∃ λ α → ∃ λ β → 0ℚ ≤ α × 0ℚ ≤ β × α + β ≡ 1ℚ × z ≡ add (scale α x₁) (scale β x₂)) → Conv G z
      fin (α , β , nα , nβ , s , e) = seg′ nα nβ s e

  side⊇ : ∀ {x} → Conv G x → Conv Skeep x
  side⊇ cx = conv-idem (conv-mono f cx)
    where
    f : ∀ {p} → G p → Conv Skeep p
    f {p} g = go (Gcases g)
      where
      go : (Vp p × c ≤ dot u p) ⊎ (p ≡ x₁ ⊎ p ≡ x₂) → Conv Skeep p
      go (inj₁ (v , ge)) = clip-gen u c {Sall} {Skeep} (λ s k → gen (keep s k))
        (λ {a} {b} {σ} {τ} sa sb _ _ nσ nτ s l → fin (chord (whole⁺ sa) (whole⁺ sb) nσ nτ s l))
        (whole⁻ v) ge
        where
        fin : ∀ {z} → (∃ λ α → ∃ λ β → 0ℚ ≤ α × 0ℚ ≤ β × α + β ≡ 1ℚ × z ≡ add (scale α x₁) (scale β x₂)) → Conv Skeep z
        fin (α , β , nα , nβ , s , e) = seg nα nβ s e
      go (inj₂ (inj₁ refl)) = cx₁
      go (inj₂ (inj₂ refl)) = cx₂
