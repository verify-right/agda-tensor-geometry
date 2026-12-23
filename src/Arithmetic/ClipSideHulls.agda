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
open import Arithmetic.ClipCutHull using (GenCut)
open import Arithmetic.ClipCutVertices using (low-vertex; mid-vertex)
import Arithmetic.ProjectionChain as PC
open import Arithmetic.ConvexSplit using (add; scale)
open import Arithmetic.ClipSideCore using ()
open import Data.Rational.Base using (1ℚ; -_; _+_; _*_)
open import Data.Rational.Tactic.RingSolver using (solve-∀)
open import Relation.Binary.Definitions using (tri<; tri≈; tri>)
open import Data.Empty using (⊥-elim)
open import Relation.Binary.PropositionalEquality using (cong; trans; subst)
open import Arithmetic.ClipWidthCut using (sites)
open import Arithmetic.ClipZeroOrder using (UOrd; DOrd)
open import Arithmetic.ConvexCalculus using (module Calc)
open import Arithmetic.ConvexSplit using (Point)
open import Arithmetic.CutMasks using (Sign; H⁺; H⁻; closedSide⁺; closedSide⁻; meet)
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
open import Data.Sum.Base using (_⊎_; inj₁; inj₂; [_,_]′)
import Data.Vec.Base as V
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym)

open Calc QPlane using (Conv; gen; conv-mono; conv-mix)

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

    -- The crossing points lie in the hull of the seam sites (Z ∩ line) ∪ C, the intersection of the two
    -- closed sides; this is weaker than lying in the hull of C when a crossing is an original site.
    record SeamSites (a b : Point) : Set where
      field
        on-line : ∀ {z} → z ∈ C → dot u (pts z) ≡ c
        cross₁  : Conv (sites pts (meet ss Z C)) a
        cross₂  : Conv (sites pts (meet ss Z C)) b

    meet⊆⁺ : ∀ {p} → sites pts (meet ss Z C) p → sites pts (closedSide⁺ ss Z C) p
    meet⊆⁺ (i , m , e) = i , proj₁ (x∈p∩q⁻ _ _ m) , e

    meet⊆⁻ : ∀ {p} → sites pts (meet ss Z C) p → sites pts (closedSide⁻ ss Z C) p
    meet⊆⁻ (i , m , e) = i , proj₂ (x∈p∩q⁻ _ _ m) , e

    -- C ⊆ meet: the added sites lie on both closed sides.
    C⊆meet : ∀ {p} → sites pts C p → sites pts (meet ss Z C) p
    C⊆meet (i , m , e) = i , x∈p∩q⁺ (x∈p∪q⁺ (inj₂ m) , x∈p∪q⁺ (inj₂ m)) , e

    mask→seam : ∀ {a b} → MaskSites C a b → SeamSites a b
    mask→seam MS = record { on-line = on-line ; cross₁ = conv-mono C⊆meet cross₁ ; cross₂ = conv-mono C⊆meet cross₂ }
      where open MaskSites MS

    keep⁺ : ∀ {p} → sites pts (Z ∪ C) p → c ≤ dot u p → sites pts (closedSide⁺ ss Z C) p
    keep⁺ (i , m , refl) ge = i , x∈p∪q⁺ ([ kept , inj₂ ]′ (x∈p∪q⁻ Z C m)) , refl
      where
      kept : i ∈ Z → i ∈ Z ∩ H⁺ ss ⊎ i ∈ C
      kept mZ = inj₁ (x∈p∩q⁺ (mZ , plus⁻ ge))

    kept⁺ : ∀ {p} → (∀ {z} → z ∈ C → dot u (pts z) ≡ c) → sites pts (closedSide⁺ ss Z C) p →
      sites pts (Z ∪ C) p × c ≤ dot u p
    kept⁺ line (i , m , refl) = [ old , new ]′ (x∈p∪q⁻ (Z ∩ H⁺ ss) C m)
      where
      old : i ∈ Z ∩ H⁺ ss → sites pts (Z ∪ C) (pts i) × c ≤ dot u (pts i)
      old mi = let mZ , mH = x∈p∩q⁻ Z (H⁺ ss) mi in (i , x∈p∪q⁺ (inj₁ mZ) , refl) , plus mH
      new : i ∈ C → sites pts (Z ∪ C) (pts i) × c ≤ dot u (pts i)
      new mC = (i , x∈p∪q⁺ (inj₂ mC) , refl) , Q.≤-reflexive (sym (line mC))

    C⊆⁺ : ∀ {p} → sites pts C p → sites pts (closedSide⁺ ss Z C) p
    C⊆⁺ (i , m , e) = i , x∈p∪q⁺ (inj₂ m) , e

    -- Theorem. The hull of the sites of the closed side c ≤ ⟨u,·⟩.
    module Plus {p₀ D′ U′} (X : Cut u c p₀ D′ U′)
      (fall : All (λ e → dot u e ≤ 0ℚ) D′) (rise : All (λ e → 0ℚ ≤ dot u e) U′)
      (sD : AllPairs Sorted D′) (sU : AllPairs Sorted U′) (oU : AllPairs (UOrd u) U′) (oD : AllPairs (DOrd u) D′)
      (MS : SeamSites (x₁ X) (x₂ X))
      (whole⁺ : ∀ {p} → sites pts (Z ∪ C) p → Conv (∈L (vertices p₀ (D′ ++ U′))) p)
      (whole⁻ : ∀ {p} → p ∈ₗ vertices p₀ (D′ ++ U′) → Conv (sites pts (Z ∪ C)) p) where
      open SeamSites MS

      plus-⊆ : ∀ {x} → Conv (sites pts (closedSide⁺ ss Z C)) x → Conv (Gen X) x
      plus-⊆ = side⊆ u c (x₁ X) (x₂ X) (sites pts (Z ∪ C)) (sites pts (closedSide⁺ ss Z C)) (_∈ₗ vertices p₀ (D′ ++ U′)) (Gen X)
        whole⁺ whole⁻ keep⁺ (kept⁺ on-line)
        (λ {a} {b} {σ} {τ} ca cb nσ nτ s l → chord-seg fall rise sD sU oU oD X ca cb nσ nτ s l)
        (conv-mono meet⊆⁺ cross₁) (conv-mono meet⊆⁺ cross₂)
        (λ v g → gen (inj₁ (v , g))) (λ g → g) (inj₂ (inj₁ refl)) (inj₂ (inj₂ refl))

      plus-⊇ : ∀ {x} → Conv (Gen X) x → Conv (sites pts (closedSide⁺ ss Z C)) x
      plus-⊇ = side⊇ u c (x₁ X) (x₂ X) (sites pts (Z ∪ C)) (sites pts (closedSide⁺ ss Z C)) (_∈ₗ vertices p₀ (D′ ++ U′)) (Gen X)
        whole⁺ whole⁻ keep⁺ (kept⁺ on-line)
        (λ {a} {b} {σ} {τ} ca cb nσ nτ s l → chord-seg fall rise sD sU oU oD X ca cb nσ nτ s l)
        (conv-mono meet⊆⁺ cross₁) (conv-mono meet⊆⁺ cross₂)
        (λ v g → gen (inj₁ (v , g))) (λ g → g) (inj₂ (inj₁ refl)) (inj₂ (inj₂ refl))

    ------------------------------------------------------------------
    -- The closed side ⟨u,·⟩ ≤ c: the same argument with the direction −u and level −c.

    private
      ninv : ∀ a → - (- a) ≡ a
      ninv = solve-∀

      dotN : ∀ p → dot (PC.neg u) p ≡ - dot u p
      dotN (p₁ , p₂) = l (proj₁ u) (proj₂ u) p₁ p₂
        where
        l : ∀ u₁ u₂ p₁ p₂ → (- u₁) * p₁ + (- u₂) * p₂ ≡ - (u₁ * p₁ + u₂ * p₂)
        l = solve-∀

      neg≤ : ∀ {a b} → - a ≤ - b → b ≤ a
      neg≤ {a} {b} h = subst₂′ (Q.neg-antimono-≤ h)
        where
        subst₂′ : - (- b) ≤ - (- a) → b ≤ a
        subst₂′ k = eqq (ninv b) (ninv a) k
          where
          eqq : ∀ {x y z w : ℚ} → x ≡ y → z ≡ w → x ≤ z → y ≤ w
          eqq refl refl k = k

      ≤neg : ∀ {a b} → a ≤ b → - b ≤ - a
      ≤neg = Q.neg-antimono-≤

      negInj : ∀ {a b} → - a ≡ - b → a ≡ b
      negInj {a} {b} h = trans (sym (ninv a)) (trans (cong (-_) h) (ninv b))

    keep⁻ : ∀ {p} → sites pts (Z ∪ C) p → - c ≤ dot (PC.neg u) p → sites pts (closedSide⁻ ss Z C) p
    keep⁻ (i , m , refl) ge = i , x∈p∪q⁺ ([ kept , inj₂ ]′ (x∈p∪q⁻ Z C m)) , refl
      where
      kept : i ∈ Z → i ∈ Z ∩ H⁻ ss ⊎ i ∈ C
      kept mZ = inj₁ (x∈p∩q⁺ (mZ , minus⁻ (neg≤ (subst (- c ≤_) (dotN (pts i)) ge))))

    kept⁻ : ∀ {p} → (∀ {z} → z ∈ C → dot u (pts z) ≡ c) → sites pts (closedSide⁻ ss Z C) p →
      sites pts (Z ∪ C) p × - c ≤ dot (PC.neg u) p
    kept⁻ line (i , m , refl) = [ old , new ]′ (x∈p∪q⁻ (Z ∩ H⁻ ss) C m)
      where
      old : i ∈ Z ∩ H⁻ ss → sites pts (Z ∪ C) (pts i) × - c ≤ dot (PC.neg u) (pts i)
      old mi = let mZ , mH = x∈p∩q⁻ Z (H⁻ ss) mi
               in (i , x∈p∪q⁺ (inj₁ mZ) , refl) , subst (- c ≤_) (sym (dotN (pts i))) (≤neg (minus mH))
      new : i ∈ C → sites pts (Z ∪ C) (pts i) × - c ≤ dot (PC.neg u) (pts i)
      new mC = (i , x∈p∪q⁺ (inj₂ mC) , refl) , subst (- c ≤_) (sym (dotN (pts i))) (Q.≤-reflexive (cong (-_) (sym (line mC))))

    C⊆⁻ : ∀ {p} → sites pts C p → sites pts (closedSide⁻ ss Z C) p
    C⊆⁻ (i , m , e) = i , x∈p∪q⁺ (inj₂ m) , e

    private
      unit-pt : ∀ p → add (scale 1ℚ p) (scale 0ℚ p) ≡ p
      unit-pt (a , b) = cong₂′ (l a) (l b)
        where
        l : ∀ a → 1ℚ * a + 0ℚ * a ≡ a
        l = solve-∀
        cong₂′ : ∀ {a b c d : ℚ} → a ≡ c → b ≡ d → (a , b) ≡ (c , d)
        cong₂′ refl refl = refl

    -- Theorem. The hull of the sites of the closed side ⟨u,·⟩ ≤ c.
    module Minus {p₀ D′ U′} (X : Cut u c p₀ D′ U′)
      (fall : All (λ e → dot u e ≤ 0ℚ) D′) (rise : All (λ e → 0ℚ ≤ dot u e) U′)
      (sD : AllPairs Sorted D′) (sU : AllPairs Sorted U′) (oU : AllPairs (UOrd u) U′) (oD : AllPairs (DOrd u) D′)
      (MS : SeamSites (x₁ X) (x₂ X))
      (whole⁺ : ∀ {p} → sites pts (Z ∪ C) p → Conv (∈L (vertices p₀ (D′ ++ U′))) p)
      (whole⁻ : ∀ {p} → p ∈ₗ vertices p₀ (D′ ++ U′) → Conv (sites pts (Z ∪ C)) p) where
      open SeamSites MS

      chordN : ∀ {a b σ τ} → Conv (∈L (vertices p₀ (D′ ++ U′))) a → Conv (∈L (vertices p₀ (D′ ++ U′))) b →
        0ℚ ≤ σ → 0ℚ ≤ τ → σ + τ ≡ 1ℚ → dot (PC.neg u) (add (scale σ a) (scale τ b)) ≡ - c →
        ∃ λ α → ∃ λ β → 0ℚ ≤ α × 0ℚ ≤ β × α + β ≡ 1ℚ × add (scale σ a) (scale τ b) ≡ add (scale α (x₁ X)) (scale β (x₂ X))
      chordN {a} {b} {σ} {τ} ca cb nσ nτ s l =
        chord-seg fall rise sD sU oU oD X ca cb nσ nτ s (negInj (trans (sym (dotN (add (scale σ a) (scale τ b)))) l))

      mix₁₂ : ∀ {z α β} → 0ℚ ≤ α → 0ℚ ≤ β → α + β ≡ 1ℚ → z ≡ add (scale α (x₁ X)) (scale β (x₂ X)) → Conv (GenCut X) z
      mix₁₂ nα nβ s refl = conv-mix _ _ nα nβ s (gen (inj₁ refl)) (gen (inj₂ (inj₁ refl)))

      lowGen : ∀ {p} → p ∈ₗ vertices p₀ (D′ ++ U′) → dot u p ≤ c → Conv (GenCut X) p
      lowGen {p} v le = go (Q.<-cmp (dot u p) c)
        where
        go : _ → Conv (GenCut X) p
        go (tri< lt _ _) = gen (inj₂ (inj₂ (low-vertex X v lt)))
        go (tri≈ _ eq _) = fin (chord-seg fall rise sD sU oU oD X (gen v) (gen v) (Q.nonNegative⁻¹ 1ℚ) Q.≤-refl
                              (Q.+-identityʳ 1ℚ) (trans (cong (dot u) (unit-pt p)) eq))
          where
          fin : (∃ λ α → ∃ λ β → 0ℚ ≤ α × 0ℚ ≤ β × α + β ≡ 1ℚ × add (scale 1ℚ p) (scale 0ℚ p) ≡ add (scale α (x₁ X)) (scale β (x₂ X))) →
            Conv (GenCut X) p
          fin (α , β , nα , nβ , s , e) = mix₁₂ nα nβ s (trans (sym (unit-pt p)) e)
        go (tri> _ _ gt) = ⊥-elim (Q.≤⇒≯ le gt)

      ge⁻ : ∀ {p} → - c ≤ dot (PC.neg u) p → dot u p ≤ c
      ge⁻ {p} g = neg≤ (subst (- c ≤_) (dotN p) g)

      cases⁻ : ∀ {p} → GenCut X p → (p ∈ₗ vertices p₀ (D′ ++ U′) × - c ≤ dot (PC.neg u) p) ⊎ (p ≡ x₁ X ⊎ p ≡ x₂ X)
      cases⁻ (inj₁ e) = inj₂ (inj₁ e)
      cases⁻ (inj₂ (inj₁ e)) = inj₂ (inj₂ e)
      cases⁻ {p} (inj₂ (inj₂ m)) = inj₁ (mid-vertex X m ,
        subst (- c ≤_) (sym (dotN p)) (≤neg (Q.<⇒≤ (Cut.mid-out X m))))

      minus-⊆ : ∀ {x} → Conv (sites pts (closedSide⁻ ss Z C)) x → Conv (GenCut X) x
      minus-⊆ = side⊆ (PC.neg u) (- c) (x₁ X) (x₂ X) (sites pts (Z ∪ C)) (sites pts (closedSide⁻ ss Z C)) (_∈ₗ vertices p₀ (D′ ++ U′)) (GenCut X)
        whole⁺ whole⁻ keep⁻ (kept⁻ on-line) chordN
        (conv-mono meet⊆⁻ cross₁) (conv-mono meet⊆⁻ cross₂)
        (λ v g → lowGen v (ge⁻ g)) cases⁻ (inj₁ refl) (inj₂ (inj₁ refl))

      minus-⊇ : ∀ {x} → Conv (GenCut X) x → Conv (sites pts (closedSide⁻ ss Z C)) x
      minus-⊇ = side⊇ (PC.neg u) (- c) (x₁ X) (x₂ X) (sites pts (Z ∪ C)) (sites pts (closedSide⁻ ss Z C)) (_∈ₗ vertices p₀ (D′ ++ U′)) (GenCut X)
        whole⁺ whole⁻ keep⁻ (kept⁻ on-line) chordN
        (conv-mono meet⊆⁻ cross₁) (conv-mono meet⊆⁻ cross₂)
        (λ v g → lowGen v (ge⁻ g)) cases⁻ (inj₁ refl) (inj₂ (inj₁ refl))
