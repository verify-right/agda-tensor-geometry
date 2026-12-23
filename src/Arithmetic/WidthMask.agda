{-# OPTIONS --safe --without-K #-}
-- The width w of a site mask, defined through the polygon of its points.
--
-- For sites pts : Fin n → ℚ² and a mask Z,
--
--     wMask Z = 0                         if Z = ∅,
--     wMask Z = width (hullPolygon …)     otherwise,
--
-- with `width P = ½ ⊙ perimeter P` (Arithmetic.PolygonWidth) and the polygon of
-- Arithmetic.HullPolygon. By Arithmetic.PolygonHullWidth.width-hull the value
-- depends only on the hull of the sites.
--
-- Theorem `wMask-poly`. If Z ≠ ∅ and a polygon Q from q has the same hull as
-- the sites of Z, then wMask Z = width Q.
-- Theorem `wMask-hull` (CutTreeValidG.Node.hull-w). If Z ≠ ∅ and every site of
-- C lies in the hull of the sites of Z, then wMask (Z ∪ C) = wMask Z.
-- Theorem `wMask-cut` (CutTreeValidG.Node.widths). For a cut X of the walk of a
-- polygon of Z ∪ C and polygons of the clipped and cut-off walks whose hulls are
-- those of Z⁺ and Z⁻:  wMask Z⁺ + wMask Z⁻ = wMask (Z ∪ C) + ‖chord‖.
--
-- Hypotheses carried by the statements: the group G of lengths with
-- homogeneous length laws (`H`), a length function ℓ on all edges (`isℓ`)
-- and, for the cut, a length of every rational vector (`total`), which holds on
-- a fixed ordered tower containing the lengths that occur.
open import Arithmetic.ConvexSplit using (Point)
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
module Arithmetic.WidthMask {n : ℕ} (pts : Fin n → Point) where

open import Arithmetic.ClipDecomp using (Cut)
open import Arithmetic.ClipPerimeter using (run; clipped)
open import Arithmetic.ClipWidthCut using (sites; hull-add; _≈ʰ_)
open import Arithmetic.ClipWidthPolygons using (clip-width-polygons)
open import Arithmetic.ConvexCalculus using (module Calc)
open import Arithmetic.Halving using (DistribOverSum)
open import Arithmetic.HullPolygon using (HullRep; hullPolygon)
open import Arithmetic.LengthHomogeneity using (Homogeneous)
open import Arithmetic.LengthLaws using (LengthLaws)
open import Arithmetic.MaskMembers
open import Arithmetic.OrderedGroup using (OrderedAbelianGroup; Scaling)
open import Arithmetic.PolygonHullWidth using (HullIncl; width-hull)
open import Arithmetic.PolygonNormalize using (dropZero)
open import Arithmetic.PolygonPerimeter using (sumV)
open import Arithmetic.PolygonWidth using (width)
open import Arithmetic.ProjectionChain using (Polygon; edges; Vec; vertices; neg; Upper; segment)
open import Arithmetic.PolygonBody using (classify; nullP)
open import Arithmetic.PolygonPerimeter using (per-unique; module Width)
open import Arithmetic.PolygonWidth using (perF-Per)
import Arithmetic.PolygonWidth as PW
open import Data.Rational.Base using (ℚ; 0ℚ; _+_; _-_; -_)
import Data.Rational.Properties as Q
open import Data.Rational.Tactic.RingSolver using (solve-∀)
open import Arithmetic.ConvexSplit using (diff)
open import Data.List.Relation.Unary.Any using (here; there)
open import Arithmetic.WalkTelescope using (QPlane)
open import Arithmetic.Zonogon using (∈L)
open import Data.Fin.Subset using (Subset; Nonempty; _∈_; _∪_)
open import Data.Fin.Subset.Properties using (x∈p∪q⁺)
open import Data.Sum.Base using (inj₁; inj₂)
open import Data.List.Base using (List; []; _∷_; _++_)
open import Data.List.Membership.Propositional using () renaming (_∈_ to _∈ˡ_)
open import Data.List.Relation.Binary.Permutation.Propositional using (_↭_)
open import Data.Product.Base using (_×_; _,_; ∃; proj₁; proj₂)
open import Level using () renaming (zero to lzero)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst)

open Calc QPlane using (Conv; gen; conv-mono; conv-idem)

module _ (G : OrderedAbelianGroup lzero lzero) (L : LengthLaws G) (S : Scaling G)
         (D : DistribOverSum G S) (H : Homogeneous G L S)
         (ℓ : Point → OrderedAbelianGroup.Carrier G) (isℓ : ∀ e → LengthLaws.IsLen L e (ℓ e)) where
  open OrderedAbelianGroup G using (Carrier; 0#) renaming (_+_ to _⊹_)

  -- The width of the polygon of a list of points.
  wList : List Point → Carrier
  wList [] = 0#
  wList (x ∷ xs) = width G L S D ℓ isℓ (HullRep.poly (hullPolygon x xs))

  wMask : Subset n → Carrier
  wMask Z = wList (members pts Z)

  -- Hull-equal lists have equal widths.
  wList-cong : ∀ {x xs y ys} →
    (∀ {z} → Conv (∈L (x ∷ xs)) z → Conv (∈L (y ∷ ys)) z) →
    (∀ {z} → Conv (∈L (y ∷ ys)) z → Conv (∈L (x ∷ xs)) z) →
    wList (x ∷ xs) ≡ wList (y ∷ ys)
  wList-cong {x} {xs} {y} {ys} f g = width-hull
    {HullRep.poly (hullPolygon x xs)} {HullRep.base (hullPolygon x xs)}
    {HullRep.poly (hullPolygon y ys)} {HullRep.base (hullPolygon y ys)}
    (λ c → HullRep.to (hullPolygon y ys) (f (HullRep.from (hullPolygon x xs) c)))
    (λ c → HullRep.to (hullPolygon x xs) (g (HullRep.from (hullPolygon y ys) c)))
    G L S D ℓ isℓ H

  -- The width of a nonempty site set is the width of a polygon with its hull.
  wMask-rep : ∀ {Z} → Nonempty Z → ∃ λ (Q : Polygon) → ∃ λ (q : Vec) →
    (∀ {x} → Conv (sites pts Z) x → Conv (∈L (vertices q (edges Q))) x) ×
    (∀ {x} → Conv (∈L (vertices q (edges Q))) x → Conv (sites pts Z) x) ×
    (wMask Z ≡ width G L S D ℓ isℓ Q)
  wMask-rep {Z} (i , i∈) =
    go (members pts Z) (λ {x} → members-sites pts Z {x}) (λ {x} → sites-members pts Z {x})
       (sites-members pts Z (i , i∈ , refl))
    where
    go : ∀ M → (∀ {x} → x ∈ˡ M → sites pts Z x) → (∀ {x} → sites pts Z x → x ∈ˡ M) → pts i ∈ˡ M →
      ∃ λ (Q : Polygon) → ∃ λ (q : Vec) →
        (∀ {x} → Conv (sites pts Z) x → Conv (∈L (vertices q (edges Q))) x) ×
        (∀ {x} → Conv (∈L (vertices q (edges Q))) x → Conv (sites pts Z) x) ×
        (wList M ≡ width G L S D ℓ isℓ Q)
    go [] ms sm ()
    go (y ∷ ys) ms sm _ = HullRep.poly R , HullRep.base R
      , (λ c → HullRep.to R (conv-idem (conv-mono (λ s → gen (sm s)) c)))
      , (λ c → conv-idem (conv-mono (λ m → gen (ms m)) (HullRep.from R c)))
      , refl
      where
      R = hullPolygon y ys

  -- Theorem. A polygon with the hull of the sites of Z has the width wMask Z.
  wMask-poly : ∀ {Z} → Nonempty Z → (Q : Polygon) (q : Vec) →
    (∀ {x} → Conv (sites pts Z) x → Conv (∈L (vertices q (edges Q))) x) →
    (∀ {x} → Conv (∈L (vertices q (edges Q))) x → Conv (sites pts Z) x) →
    wMask Z ≡ width G L S D ℓ isℓ Q
  wMask-poly {Z} ne Q q f g with wMask-rep ne
  ... | Q₀ , q₀ , f₀ , g₀ , e = trans e (width-hull {Q₀} {q₀} {Q} {q}
    (λ c → f (g₀ c)) (λ c → f₀ (g c)) G L S D ℓ isℓ H)

  -- Theorem. Hull-equal nonempty site sets have equal widths.
  wMask-≈ʰ : ∀ {X Y} → Nonempty X → Nonempty Y → _≈ʰ_ pts X Y → wMask X ≡ wMask Y
  wMask-≈ʰ {X} {Y} nx ny (f , g) with wMask-rep ny
  ... | Q , q , fY , gY , e = trans (wMask-poly nx Q q (λ c → fY (f c)) (λ c → g (gY c))) (sym e)

  -- Theorem (CutTreeValidG.Node.hull-w).
  wMask-hull : ∀ Z C → Nonempty Z → (∀ {z} → z ∈ C → Conv (sites pts Z) (pts z)) → wMask (Z ∪ C) ≡ wMask Z
  wMask-hull Z C ne@(i , i∈) inside = wMask-≈ʰ (i , x∈p∪q⁺ (inj₁ i∈)) ne (hull-add pts Z C inside)

  -- Theorem. The width of the segment (e, −e) is the length of e.
  open Width G L S D using (W; segment-Per; segment-W)

  width-segment : ∀ e (ue : Upper e) {l} → LengthLaws.IsLen L e l → width G L S D ℓ isℓ (segment e ue) ≡ l
  width-segment e ue {l} le = trans
    (cong W (per-unique G L (perF-Per G L S D ℓ isℓ (edges (segment e ue))) (segment-Per le)))
    (segment-W le)

  private
    sub-add : ∀ a b → a + (b - a) ≡ b
    sub-add = solve-∀

    sub-add′ : ∀ a b → (a + (b - a)) + - (b - a) ≡ a
    sub-add′ = solve-∀

    add-neg : ∀ a b → b + - (b - a) ≡ a
    add-neg = solve-∀

    add-neg′ : ∀ a b → (b + - (b - a)) + - (- (b - a)) ≡ b
    add-neg′ = solve-∀

    sub-zero : ∀ a b → b - a ≡ 0ℚ → b ≡ a
    sub-zero a b h = trans (sym (sub-add a b)) (trans (cong (a +_) h) (Q.+-identityʳ a))

  -- Theorem (CutTreeValidG.Node.flat-w). A site set whose hull is the segment
  -- [a,b] has width ‖b − a‖.
  wMask-flat : ∀ {K} → Nonempty K → ∀ a b {l} →
    (∀ {x} → Conv (sites pts K) x → Conv (∈L (a ∷ b ∷ [])) x) →
    (∀ {x} → Conv (∈L (a ∷ b ∷ [])) x → Conv (sites pts K) x) →
    LengthLaws.IsLen L (diff b a) l → wMask K ≡ l
  wMask-flat {K} ne (a₁ , a₂) (b₁ , b₂) {l} f g le with classify (b₁ - a₁ , b₂ - a₂)
  ... | inj₁ ue = trans
    (wMask-poly ne (segment _ ue) (a₁ , a₂) (λ c → conv-mono (λ {x} → ⊆V) (f c)) (λ c → g (conv-mono (λ {x} → V⊆) c)))
    (width-segment _ ue le)
    where
    ⊆V : ∀ {x} → x ∈ˡ ((a₁ , a₂) ∷ (b₁ , b₂) ∷ []) → x ∈ˡ vertices (a₁ , a₂) (edges (segment _ ue))
    ⊆V (here e) = here e
    ⊆V (there (here e)) = there (here (trans e (cong₂ _,_ (sym (sub-add a₁ b₁)) (sym (sub-add a₂ b₂)))))
    V⊆ : ∀ {x} → x ∈ˡ vertices (a₁ , a₂) (edges (segment _ ue)) → x ∈ˡ ((a₁ , a₂) ∷ (b₁ , b₂) ∷ [])
    V⊆ (here e) = here e
    V⊆ (there (here e)) = there (here (trans e (cong₂ _,_ (sub-add a₁ b₁) (sub-add a₂ b₂))))
    V⊆ (there (there (here e))) = here (trans e (cong₂ _,_ (sub-add′ a₁ b₁) (sub-add′ a₂ b₂)))
  ... | inj₂ (inj₁ un) = trans
    (wMask-poly ne (segment _ un) (b₁ , b₂) (λ c → conv-mono (λ {x} → ⊆V) (f c)) (λ c → g (conv-mono (λ {x} → V⊆) c)))
    (width-segment _ un (LengthLaws.len-neg L le))
    where
    ⊆V : ∀ {x} → x ∈ˡ ((a₁ , a₂) ∷ (b₁ , b₂) ∷ []) → x ∈ˡ vertices (b₁ , b₂) (edges (segment _ un))
    ⊆V (here e) = there (here (trans e (sym (cong₂ _,_ (add-neg a₁ b₁) (add-neg a₂ b₂)))))
    ⊆V (there (here e)) = here e
    V⊆ : ∀ {x} → x ∈ˡ vertices (b₁ , b₂) (edges (segment _ un)) → x ∈ˡ ((a₁ , a₂) ∷ (b₁ , b₂) ∷ [])
    V⊆ (here e) = there (here e)
    V⊆ (there (here e)) = here (trans e (cong₂ _,_ (add-neg a₁ b₁) (add-neg a₂ b₂)))
    V⊆ (there (there (here e))) = there (here (trans e (cong₂ _,_ (add-neg′ a₁ b₁) (add-neg′ a₂ b₂))))
  ... | inj₂ (inj₂ z) = trans (trans
    (wMask-poly ne nullP (a₁ , a₂) (λ c → conv-mono (λ {x} → ⊆V) (f c)) (λ c → g (conv-mono (λ {x} → V⊆) c)))
    (PW.W-null G L S D ℓ isℓ))
    (sym (LengthLaws.len-unique L (subst (λ v → LengthLaws.IsLen L v l) z le) (LengthLaws.len-zero L)))
    where
    b₁≡a₁ : b₁ ≡ a₁
    b₁≡a₁ = sub-zero a₁ b₁ (cong proj₁ z)
    b₂≡a₂ : b₂ ≡ a₂
    b₂≡a₂ = sub-zero a₂ b₂ (cong proj₂ z)
    ⊆V : ∀ {x} → x ∈ˡ ((a₁ , a₂) ∷ (b₁ , b₂) ∷ []) → x ∈ˡ ((a₁ , a₂) ∷ [])
    ⊆V (here e) = here e
    ⊆V (there (here e)) = here (trans e (cong₂ _,_ b₁≡a₁ b₂≡a₂))
    V⊆ : ∀ {x} → x ∈ˡ ((a₁ , a₂) ∷ []) → x ∈ˡ ((a₁ , a₂) ∷ (b₁ , b₂) ∷ [])
    V⊆ (here e) = here e

  -- Theorem (CutTreeValidG.Node.widths). The width identity of a cut of the
  -- polygon of Z ∪ C, for polygons of the two sides with the hulls of Z⁺, Z⁻.
  module Cutting (total : ∀ v → ∃ λ a → LengthLaws.IsLen L v a) where
    wMask-cut : ∀ {u c p₀ D′ U′} (X : Cut u c p₀ D′ U′) (Z⁺ Z⁻ Zc K : Subset n) →
      Nonempty Z⁺ → Nonempty Z⁻ → Nonempty Zc →
      (Q⁺ Q⁻ P : Polygon) (q⁺ q⁻ qP : Vec) →
      edges P ↭ D′ ++ U′ → edges Q⁺ ↭ dropZero (clipped X) →
      edges Q⁻ ↭ dropZero (run X ++ neg (sumV (run X)) ∷ []) →
      (∀ {x} → Conv (sites pts Z⁺) x → Conv (∈L (vertices q⁺ (edges Q⁺))) x) →
      (∀ {x} → Conv (∈L (vertices q⁺ (edges Q⁺))) x → Conv (sites pts Z⁺) x) →
      (∀ {x} → Conv (sites pts Z⁻) x → Conv (∈L (vertices q⁻ (edges Q⁻))) x) →
      (∀ {x} → Conv (∈L (vertices q⁻ (edges Q⁻))) x → Conv (sites pts Z⁻) x) →
      (∀ {x} → Conv (sites pts Zc) x → Conv (∈L (vertices qP (edges P))) x) →
      (∀ {x} → Conv (∈L (vertices qP (edges P))) x → Conv (sites pts Zc) x) →
      (∀ {l} → LengthLaws.IsLen L (sumV (run X)) l → wMask K ≡ l) →
      wMask Z⁺ ⊹ wMask Z⁻ ≡ wMask Zc ⊹ wMask K
    wMask-cut X Z⁺ Z⁻ Zc K n⁺ n⁻ nc Q⁺ Q⁻ P q⁺ q⁻ qP pP p⁺ p⁻ f⁺ g⁺ f⁻ g⁻ fP gP flat =
      let l , C , eq = clip-width-polygons G L S D H ℓ isℓ total X P Q⁺ Q⁻ pP p⁺ p⁻
      in trans (cong₂ _⊹_ (wMask-poly n⁺ Q⁺ q⁺ f⁺ g⁺) (wMask-poly n⁻ Q⁻ q⁻ f⁻ g⁻))
      (trans eq (cong₂ _⊹_ (sym (wMask-poly nc P qP fP gP)) (sym (flat C))))
