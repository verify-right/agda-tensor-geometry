{-# OPTIONS --safe --without-K #-}
-- Geometric facts for one node of the A.9 cut tree (Eto, Lemma A.9).
--
-- For a splitting witness w of Z and any mask C of added seam sites, with
-- E the seam extremes of Arithmetic.SplittingSeam:
--
--   seam⊆K   E ⊆ K = meet ss Z C                    (field E⊆K of Node)
--   ne⁺ ne⁻  Y⁺ and Y⁻ are nonempty                 (fields ne⁺, ne⁻)
--
-- These discharge two of the fields of
-- Arithmetic.CutTreeValidG.Node for the chooser `chooseSeamCut`. The
-- remaining fields are the hull facts hull±, the width equations
-- w Z± = w Y± (Theorem A.6(a)), `widths`, `hull-w`, `flat-w`, and the
-- site certificates `cert`, `line`, which depend on a metric.
module Arithmetic.SplittingNode where

open import Arithmetic.ConvexSplit using (Point)
open import Arithmetic.CutMasks using (meet; zeroPart; cut-meet; Z₀; side₀; ⊕; 0s; ⊖; Sign)
open import Arithmetic.CutTreeMeasure
open import Arithmetic.SplittingChooser
open import Arithmetic.SplittingSeam
open import Data.Fin.Base using (Fin)
open import Data.Fin.Subset using (Subset; _∈_; _⊆_; Nonempty; inside; outside)
open import Data.Fin.Subset.Properties using (x∈p∩q⁺; x∈p∩q⁻; x∈p∪q⁺; p⊆p∪q; q⊆p∪q)
open import Data.Nat.Base using (ℕ)
open import Data.Product.Base using (_,_; proj₁; proj₂)
open import Data.Sum.Base using (inj₁; inj₂)
open import Data.Vec.Base using (Vec; map)
open import Data.Vec.Properties using (map-cong; lookup-map; lookup⇒[]=; []=⇒lookup)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; subst; sym)

module _ {n : ℕ} (pts : Vec Point n) where

  private
    isSide-zero : ∀ t → isSide 0s t ≡ side₀ t
    isSide-zero ⊕ = refl
    isSide-zero 0s = refl
    isSide-zero ⊖ = refl

    online⊆zeroPart : ∀ (ss : Vec Sign n) (Z C : Subset n) → online ss Z ⊆ zeroPart ss Z C
    online⊆zeroPart ss Z C {k} k∈ with x∈p∩q⁻ _ _ k∈
    ... | k∈Z , k∈m = p⊆p∪q C (x∈p∩q⁺ (k∈Z , subst (k ∈_) (map-cong isSide-zero ss) k∈m))

  -- E ⊆ K.
  seam⊆K : ∀ {Z} (w : SplitWitness pts Z) (C : Subset n) →
    seamMask pts w ⊆ meet (seamSigns pts (proj₁ w) (proj₁ (proj₂ w))) Z C
  seam⊆K {Z} w C {k} k∈ = subst (k ∈_) (sym (cut-meet ss Z C)) (online⊆zeroPart ss Z C (seam-⊆ pts w k∈))
    where ss = seamSigns pts (proj₁ w) (proj₁ (proj₂ w))

  -- Y⁺ and Y⁻ are nonempty.
  ne⁺ : ∀ {Z} (w : SplitWitness pts Z) (E : Subset n) →
    Nonempty (Y⁺ (seamSigns pts (proj₁ w) (proj₁ (proj₂ w))) Z E)
  ne⁺ (i , j , u , v , (_ , _ , u∈ , _) , _ , pos , _) E =
    u , x∈p∪q⁺ (inj₁ (open⁺∋ pts i j _ u u∈ pos))

  ne⁻ : ∀ {Z} (w : SplitWitness pts Z) (E : Subset n) →
    Nonempty (Y⁻ (seamSigns pts (proj₁ w) (proj₁ (proj₂ w))) Z E)
  ne⁻ (i , j , u , v , (_ , _ , _ , v∈) , _ , _ , neg) E =
    v , x∈p∪q⁺ (inj₁ (open⁻∋ pts i j _ v v∈ neg))
