{-# OPTIONS --safe --without-K #-}
-- The crossings of a line with the hull of a list of points, without a chord hypothesis.
--
-- Setting. Z is a list of points with a ∈ Z strictly left and b ∈ Z strictly right of the
-- line of (p, q), and the line meets conv Z in two distinct points: p ≠ q lie in conv Z.
-- The list Z is a site vector (Data.Vec.fromList) with all sites selected.
--
-- Theorem `crossings-of-polygon`: Crossings p q Z.
-- Proof. With u = edgeN p q and c = edgeK p q, orient p q x = c − ⟨u,x⟩ (orient-affine), so
-- a, b lie strictly on the two sides of ⟨u,·⟩ = c. Arithmetic.CutDataCrossings.line-chord
-- states that conv Z ∩ {⟨u,·⟩ = c} lies in the segment [x₁, x₂] of the crossings of the
-- polygon of Z; this is the chord property LH of Arithmetic.EdgeCutHalf. The crossings are
-- distinct: otherwise p and q, which lie on the line in conv Z, would both equal x₁.
module Arithmetic.EdgeCutCrossings where

open import Arithmetic.ConvexCalculus using (module Calc)
open import Arithmetic.ConvexSplit using (Point; add; scale)
import Arithmetic.CutDataCrossings as CDC
open import Arithmetic.ClipWidthCut using (sites)
open import Arithmetic.EdgeCutGeometry using (Crossings)
open import Arithmetic.EdgeCutHalf using (crossings-of-LH)
open import Arithmetic.HullHalfPlane using (edgeN; edgeK; orient-affine)
open import Arithmetic.Orientation using (orient; orient-same₂; orient-same₃)
open import Arithmetic.PlanarHull using (InHull)
open import Arithmetic.PlanarSeparationInstance using (hull→conv; conv→hull)
open import Arithmetic.ProjectionChain using (dot)
open import Arithmetic.WalkTelescope using (QPlane)
open import Arithmetic.Zonogon using (∈L)
open import Data.Empty using (⊥)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Fin.Subset using (⊤; Nonempty) renaming (_∈_ to _∈ˢ_)
open import Data.Fin.Subset.Properties using (∈⊤)
open import Data.List.Base using (List; []; _∷_; length)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Product.Base using (_×_; _,_; ∃; proj₁; proj₂)
open import Data.Rational.Base using (ℚ; 0ℚ; 1ℚ; _<_; _≤_; _-_; _+_; _*_)
import Data.Rational.Properties as Q
open import Data.Rational.Tactic.RingSolver using (solve-∀)
import Data.Vec.Base as V
open import Data.Vec.Membership.Propositional.Properties using (∈-fromList⁻; ∈-lookup)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst; subst₂)

open Calc QPlane using (Conv; gen; conv-mono; conv-mix)

private
  -- The index of a member in the site vector of a list.
  index : ∀ (Z : List Point) {x} → x ∈ Z → ∃ λ i → V.lookup (V.fromList Z) i ≡ x
  index (_ ∷ _) (here refl) = zero , refl
  index (_ ∷ Z) (there m) = let i , e = index Z m in suc i , e

  member : ∀ (Z : List Point) (i : Fin (length Z)) → V.lookup (V.fromList Z) i ∈ Z
  member Z i = ∈-fromList⁻ (∈-lookup i (V.fromList Z))

  cancel : ∀ k d → (k - d) + d ≡ k
  cancel = solve-∀

  lt-sub : ∀ {d k} → 0ℚ < k - d → d < k
  lt-sub {d} {k} h = subst₂ _<_ (Q.+-identityˡ d) (cancel k d) (Q.+-monoˡ-< d h)

  gt-sub : ∀ {d k} → k - d < 0ℚ → k < d
  gt-sub {d} {k} h = subst₂ _<_ (cancel k d) (Q.+-identityˡ d) (Q.+-monoˡ-< d h)

  dot-on-line : ∀ {k d} → k - d ≡ 0ℚ → d ≡ k
  dot-on-line {k} {d} h = trans (rev k d) (trans (cong (k -_) h) (z k))
    where
    rev : ∀ k d → d ≡ k - (k - d)
    rev = solve-∀
    z : ∀ k → k - 0ℚ ≡ k
    z = solve-∀

  line-on : ∀ {k d} → d ≡ k → k - d ≡ 0ℚ
  line-on {k} {d} h = trans (cong (k -_) h) (Q.+-inverseʳ k)

  combo : ∀ α β y → α + β ≡ 1ℚ → add (scale α y) (scale β y) ≡ y
  combo α β (y₁ , y₂) s = cong₂ _,_ (l α β y₁ s) (l α β y₂ s)
    where
    l : ∀ α β y → α + β ≡ 1ℚ → α * y + β * y ≡ y
    l α β y s = trans (sym (Q.*-distribʳ-+ y α β)) (trans (cong (_* y) s) (Q.*-identityˡ y))

module _ (p q : Point) (Z : List Point) {a b : Point} (a∈ : a ∈ Z) (a⁺ : 0ℚ < orient p q a)
  (b∈ : b ∈ Z) (b⁻ : orient p q b < 0ℚ)
  (ip : InHull Z p) (iq : InHull Z q) (p≢q : p ≡ q → ⊥) where

  private
    pts = V.fromList Z
    u = edgeN p q
    c = edgeK p q
    ia = index Z a∈
    ib = index Z b∈
    ne : Nonempty {length Z} ⊤
    ne = proj₁ ia , ∈⊤

    side : ∀ x → orient p q x ≡ c - dot u x
    side = orient-affine p q

    a<c : dot u (V.lookup pts (proj₁ ia)) < c
    a<c = lt-sub (subst (0ℚ <_) (trans (cong (orient p q) (sym (proj₂ ia))) (side _)) a⁺)

    c<b : c < dot u (V.lookup pts (proj₁ ib))
    c<b = gt-sub (subst (_< 0ℚ) (trans (cong (orient p q) (sym (proj₂ ib))) (side _)) b⁻)


    x₁ x₂ : Point
    x₁ = CDC.crossing₁ pts u c ⊤ ne {proj₁ ia} {proj₁ ib} ∈⊤ ∈⊤ a<c c<b
    x₂ = CDC.crossing₂ pts u c ⊤ ne {proj₁ ia} {proj₁ ib} ∈⊤ ∈⊤ a<c c<b

    to-sites : ∀ {x} → x ∈ Z → ∃ λ i → i ∈ˢ ⊤ × V.lookup pts i ≡ x
    to-sites m = let i , e = index Z m in i , ∈⊤ , e

    from-sites : ∀ {x} → (∃ λ i → i ∈ˢ ⊤ × V.lookup pts i ≡ x) → x ∈ Z
    from-sites (i , _ , refl) = member Z i

    hull-sites : ∀ {x} → InHull Z x → Conv (sites (V.lookup pts) ⊤) x
    hull-sites h = conv-mono to-sites (hull→conv h)

    on₁ : orient p q x₁ ≡ 0ℚ
    on₁ = trans (side x₁) (line-on (CDC.crossing₁-line pts u c ⊤ ne {proj₁ ia} {proj₁ ib} ∈⊤ ∈⊤ a<c c<b))

    on₂ : orient p q x₂ ≡ 0ℚ
    on₂ = trans (side x₂) (line-on (CDC.crossing₂-line pts u c ⊤ ne {proj₁ ia} {proj₁ ib} ∈⊤ ∈⊤ a<c c<b))

    in-Z : ∀ {x} → Conv (sites (V.lookup pts) ⊤) x → InHull Z x
    in-Z h = conv→hull (conv-mono (λ s → from-sites s) h)

    chord : ∀ {x} → InHull Z x → orient p q x ≡ 0ℚ →
      ∃ λ α → ∃ λ β → 0ℚ ≤ α × 0ℚ ≤ β × α + β ≡ 1ℚ × x ≡ add (scale α x₁) (scale β x₂)
    chord {x} h l = CDC.line-chord pts u c ⊤ ne {proj₁ ia} {proj₁ ib} ∈⊤ ∈⊤ a<c c<b (hull-sites h) (dot-on-line (trans (sym (side x)) l))

    LH : ∀ {x} → InHull Z x → orient p q x ≡ 0ℚ → InHull (x₁ ∷ x₂ ∷ []) x
    LH {x} h l = go (chord h l)
      where
      go : (∃ λ α → ∃ λ β → 0ℚ ≤ α × 0ℚ ≤ β × α + β ≡ 1ℚ × x ≡ add (scale α x₁) (scale β x₂)) →
        InHull (x₁ ∷ x₂ ∷ []) x
      go (α , β , nα , nβ , s , e) = conv→hull (subst (Conv (∈L (x₁ ∷ x₂ ∷ []))) (sym e)
        (conv-mix α β nα nβ s (gen (here refl)) (gen (there (here refl)))))

    distinct : x₁ ≡ x₂ → ⊥
    distinct e = p≢q (trans (pt ip (orient-same₂ p q)) (sym (pt iq (orient-same₃ p q))))
      where
      pt′ : ∀ {x} → (∃ λ α → ∃ λ β → 0ℚ ≤ α × 0ℚ ≤ β × α + β ≡ 1ℚ × x ≡ add (scale α x₁) (scale β x₂)) → x ≡ x₁
      pt′ (α , β , _ , _ , s , eq) = trans eq (trans (cong (λ y → add (scale α x₁) (scale β y)) (sym e)) (combo α β x₁ s))
      pt : ∀ {x} → InHull Z x → orient p q x ≡ 0ℚ → x ≡ x₁
      pt h l = pt′ (chord h l)

  -- Abstract: clients use the fields of Crossings and must not unfold the cut of the polygon.
  abstract
    crossings-of-polygon : Crossings p q Z
    crossings-of-polygon = crossings-of-LH p q Z x₁ x₂ on₁ on₂ (in-Z (CDC.crossing₁-conv pts u c ⊤ ne {proj₁ ia} {proj₁ ib} ∈⊤ ∈⊤ a<c c<b)) (in-Z (CDC.crossing₂-conv pts u c ⊤ ne {proj₁ ia} {proj₁ ib} ∈⊤ ∈⊤ a<c c<b)) distinct LH
