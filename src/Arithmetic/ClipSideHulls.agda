{-# OPTIONS --safe --without-K #-}
-- The hulls of the two closed sides of a cut of a convex polygon.
--
-- Data. Sites pts i ∈ ℚ², masks Z, C, a sign vector ss, a direction u and a
-- level c, and a cut X of the walk of the hull of the sites Z ∪ C
-- (Arithmetic.ClipDecomp.Cut).
--
--   SignLink   i ∈ H⁺ ss ⇔ c ≤ ⟨u,pts i⟩ and i ∈ H⁻ ss ⇔ ⟨u,pts i⟩ ≤ c;
--   MaskSites  the sites of C lie on the line ⟨u,·⟩ = c, and the crossing
--              points x₁, x₂ of X lie in the hull of the sites of C;
--   whole      the hull of the sites Z ∪ C is the hull of the vertices of the walk.
--
-- Theorem `plus-hull`.  Conv (sites (closedSide⁺ ss Z C)) = Conv (Gen X).
--
-- Proof. Arithmetic.ClipSideCore.side-hull with the chords of
-- Arithmetic.ClipSegmentIn.chord-seg.
module Arithmetic.ClipSideHulls where

open import Arithmetic.ClipChordPosition using ()
open import Arithmetic.ClipConvGen using ()
open import Arithmetic.ClipDecomp using (Cut)
open import Arithmetic.ClipHull using (Gen; x₁; x₂)
open import Arithmetic.ClipSegmentIn using (chord-seg)
open import Arithmetic.ClipSideCore using (side⊆; side⊇)
open import Arithmetic.ClipWidthCut using (sites)
open import Arithmetic.ClipZeroOrder using (UOrd; DOrd)
open import Arithmetic.ConvexCalculus using (module Calc)
open import Arithmetic.ConvexSplit using (Point)
open import Arithmetic.CutMasks using (Sign; H⁺; H⁻; closedSide⁺; closedSide⁻)
open import Arithmetic.ProjectionChain using (Vec; dot; vertices; Sorted)
open import Arithmetic.WalkTelescope using (QPlane)
open import Arithmetic.Zonogon using (∈L)
open import Data.Fin.Base using (Fin)
open import Data.Fin.Subset using (Subset; _∈_; _∪_; _∩_)
open import Data.Fin.Subset.Properties using (x∈p∪q⁺; x∈p∪q⁻; x∈p∩q⁺; x∈p∩q⁻)
open import Data.List.Base using (_++_)
open import Data.List.Membership.Propositional using () renaming (_∈_ to _∈ₗ_)
open import Data.List.Relation.Unary.All using (All)
open import Data.List.Relation.Unary.AllPairs using (AllPairs)
open import Data.Nat.Base using (ℕ)
open import Data.Product.Base using (_×_; _,_; ∃; proj₁; proj₂)
open import Data.Rational.Base using (ℚ; 0ℚ; _≤_; _<_)
import Data.Rational.Properties as Q
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
import Data.Vec.Base as V
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym)

open Calc QPlane using (Conv; gen; conv-mono)

module _ {n : ℕ} (pts : Fin n → Point) (u : Vec) (c : ℚ) (ss : V.Vec Sign n) where

  -- The abstract signs describe the closed half-planes of the functional.
  record SignLink : Set where
    field
      plus   : ∀ {i} → i ∈ H⁺ ss → c ≤ dot u (pts i)
      plus⁻  : ∀ {i} → c ≤ dot u (pts i) → i ∈ H⁺ ss
      minus  : ∀ {i} → i ∈ H⁻ ss → dot u (pts i) ≤ c
      minus⁻ : ∀ {i} → dot u (pts i) ≤ c → i ∈ H⁻ ss

  -- The sites of C lie on the cut line and carry its crossing points.
  record MaskSites (C : Subset n) (a b : Point) : Set where
    field
      on-line : ∀ {z} → z ∈ C → dot u (pts z) ≡ c
      cross₁  : Conv (sites pts C) a
      cross₂  : Conv (sites pts C) b

  module _ (L : SignLink) (Z C : Subset n) where
    open SignLink L

    keep⁺ : ∀ {p} → sites pts (Z ∪ C) p → c ≤ dot u p → sites pts (closedSide⁺ ss Z C) p
    keep⁺ (i , m , refl) ge with x∈p∪q⁻ Z C m
    ... | inj₁ mZ = i , x∈p∪q⁺ (inj₁ (x∈p∩q⁺ (mZ , plus⁻ ge))) , refl
    ... | inj₂ mC = i , x∈p∪q⁺ (inj₂ mC) , refl

    kept⁺ : ∀ {p} → (∀ {z} → z ∈ C → dot u (pts z) ≡ c) → sites pts (closedSide⁺ ss Z C) p →
      sites pts (Z ∪ C) p × c ≤ dot u p
    kept⁺ line (i , m , refl) with x∈p∪q⁻ (Z ∩ H⁺ ss) C m
    ... | inj₁ mi with x∈p∩q⁻ Z (H⁺ ss) mi
    ...   | mZ , mH = (i , x∈p∪q⁺ (inj₁ mZ) , refl) , plus mH
    kept⁺ line (i , m , refl) | inj₂ mC = (i , x∈p∪q⁺ (inj₂ mC) , refl) , Q.≤-reflexive (sym (line mC))

    C⊆⁺ : ∀ {p} → sites pts C p → sites pts (closedSide⁺ ss Z C) p
    C⊆⁺ (i , m , e) = i , x∈p∪q⁺ (inj₂ m) , e

    -- Theorem. The hull of the sites of the closed side c ≤ ⟨u,·⟩.
    module Plus {p₀ D′ U′} (X : Cut u c p₀ D′ U′)
      (fall : All (λ e → dot u e ≤ 0ℚ) D′) (rise : All (λ e → 0ℚ ≤ dot u e) U′)
      (sD : AllPairs Sorted D′) (sU : AllPairs Sorted U′) (oU : AllPairs (UOrd u) U′) (oD : AllPairs (DOrd u) D′)
      (MS : MaskSites C (x₁ X) (x₂ X))
      (whole⁺ : ∀ {p} → sites pts (Z ∪ C) p → Conv (∈L (vertices p₀ (D′ ++ U′))) p)
      (whole⁻ : ∀ {p} → p ∈ₗ vertices p₀ (D′ ++ U′) → Conv (sites pts (Z ∪ C)) p) where
      open MaskSites MS

      plus-⊆ : ∀ {x} → Conv (sites pts (closedSide⁺ ss Z C)) x → Conv (Gen X) x
      plus-⊆ = side⊆ u c (x₁ X) (x₂ X) (sites pts (Z ∪ C)) (sites pts (closedSide⁺ ss Z C)) (_∈ₗ vertices p₀ (D′ ++ U′)) (Gen X)
        whole⁺ whole⁻ keep⁺ (kept⁺ on-line)
        (λ {a} {b} {σ} {τ} ca cb nσ nτ s l → chord-seg fall rise sD sU oU oD X ca cb nσ nτ s l)
        (conv-mono C⊆⁺ cross₁) (conv-mono C⊆⁺ cross₂)
        (λ v g → gen (inj₁ (v , g))) (λ g → g) (inj₂ (inj₁ refl)) (inj₂ (inj₂ refl))

      plus-⊇ : ∀ {x} → Conv (Gen X) x → Conv (sites pts (closedSide⁺ ss Z C)) x
      plus-⊇ = side⊇ u c (x₁ X) (x₂ X) (sites pts (Z ∪ C)) (sites pts (closedSide⁺ ss Z C)) (_∈ₗ vertices p₀ (D′ ++ U′)) (Gen X)
        whole⁺ whole⁻ keep⁺ (kept⁺ on-line)
        (λ {a} {b} {σ} {τ} ca cb nσ nτ s l → chord-seg fall rise sD sU oU oD X ca cb nσ nτ s l)
        (conv-mono C⊆⁺ cross₁) (conv-mono C⊆⁺ cross₂)
        (λ v g → gen (inj₁ (v , g))) (λ g → g) (inj₂ (inj₁ refl)) (inj₂ (inj₂ refl))
