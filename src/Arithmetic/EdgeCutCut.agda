{-# OPTIONS --safe --without-K #-}
-- The field `cut` of NodeGeomHyp (Arithmetic.NodeGeomWidth) for the edge cut
-- (Arithmetic.EdgeCutGeometry.mk-cut) of Z ++ E along the line of (p, q),
-- with E = [x₁, x₂] the ordered crossings of Arithmetic.EdgeCutCrossingsOrdered.
--
-- Proof. u = −edgeN p q, c = −edgeK p q give orient p q x = ⟨u,x⟩ − c, so the sign vector of the
-- cut agrees with that of Arithmetic.CutDataCrossings (Arithmetic.EdgeCutSign.signOf-orient).
-- `cutData-of-crossings` (b below, a above) gives CutData on the sites Z ++ [c₁, c₂], where
-- c₁, c₂ are the crossings of the cut of the polygon of Z alone. The crossings x₁X, x₂X of the cut X
-- of the polygon of Z ∪ C agree with them up to order (Arithmetic.CutCrossingsOrdered.identification),
-- so Arithmetic.CutDataOnList moves the CutData to any universe covering Z ++ E, with
-- chord x₂X − x₁X = x₂ − x₁ (CutDataCrossings.chord-diff).
module Arithmetic.EdgeCutCut where

open import Arithmetic.ClipPerimeter using (run)
open import Arithmetic.ConvexSplit using (Point; add; diff)
import Arithmetic.CutDataCrossings as CDC
open import Arithmetic.CutData using (CutData)
open import Arithmetic.CutDataCrossings using (chord-diff)
open import Arithmetic.CutDataOnList using (cutData-on-list)
open import Arithmetic.CutMasks using (closedSide⁺; closedSide⁻; meet)
open import Arithmetic.CutSeamSites using (signOf)
open import Arithmetic.EdgeCutCrossingsOrdered using (module Setup; crossings-ordered; ordered-x₁; ordered-x₂)
open import Arithmetic.EdgeCutGeometry using (Crossings; edgeSign; mk-cut)
open import Arithmetic.EdgeCutLine using (index; member; hull-sites; module Chord)
open import Arithmetic.EdgeCutSign using (signOf-orient)
open import Arithmetic.Orientation using (orient)
open import Arithmetic.PlanarHull using (InHull)
open import Arithmetic.PointCutFlatten using (Covers)
open import Arithmetic.PointUniverse using (maskOf)
open import Arithmetic.PolygonPerimeter using (sumV)
open import Arithmetic.SeamCrossings using (form)
open import Arithmetic.SegmentEndpoints using (Seg)
open import Data.Empty using (⊥)
open import Data.Fin.Base using (Fin)
open import Data.Fin.Subset using (Subset; ⊤; _∪_)
import Data.Fin.Subset
open import Data.Fin.Subset.Properties using (∈⊤)
open import Data.List.Base using (List; []; _∷_; _++_)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Membership.Propositional.Properties using (∈-++⁺ˡ; ∈-++⁺ʳ; ∈-++⁻)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Nat.Base using (ℕ)
open import Data.Product.Base using (_×_; _,_; ∃; proj₁; proj₂)
open import Data.Rational.Base using (0ℚ; _<_)
import Data.Rational.Base
open import Data.Rational.Tactic.RingSolver using (solve-∀)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂; [_,_]′)
open import Data.Vec.Base using (Vec; lookup)
import Data.Vec.Base as V
import Data.Vec.Properties as VP
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst)

private
  add-diff : ∀ x v y → add x v ≡ y → v ≡ diff y x
  add-diff (x₁ , x₂) (v₁ , v₂) .(add (x₁ , x₂) (v₁ , v₂)) refl = cong₂ _,_ (l x₁ v₁) (l x₂ v₂)
    where l : ∀ x v → v ≡ (x Data.Rational.Base.+ v) Data.Rational.Base.- x
          l = solve-∀

module _ (p q : Point) (Z : List Point) {a b : Point} (a∈ : a ∈ Z) (a⁺ : 0ℚ < orient p q a)
  (b∈ : b ∈ Z) (b⁻ : orient p q b < 0ℚ)
  (ip : InHull Z p) (iq : InHull Z q) (p≢q : p ≡ q → ⊥) where

  private
    module S = Setup p q Z a∈ a⁺ b∈ b⁻
    open S using (pts; u; c; ne; ia; ib; below; above; off)
    open S.CO using (x₁X; x₂X; c₁; c₂; identification; X)

    chordC : ∀ {x} → InHull Z x → orient p q x ≡ 0ℚ → Seg c₁ c₂ x
    chordC h l = CDC.line-chord pts u c ⊤ ne {proj₁ ib} {proj₁ ia} ∈⊤ ∈⊤ below above (hull-sites Z h) (off l)

    nc : c₁ ≡ c₂ → ⊥
    nc = Chord.distinct p q Z c₁ c₂ chordC ip iq p≢q

    cd = CDC.cutData-of-crossings pts u c ⊤ ne {proj₁ ib} {proj₁ ia} ∈⊤ ∈⊤ below above

    id : (x₁X ≡ c₁ × x₂X ≡ c₂) ⊎ (x₁X ≡ c₂ × x₂X ≡ c₁)
    id = identification nc

    chord-eq : sumV (run X) ≡ diff x₂X x₁X
    chord-eq = add-diff x₁X (sumV (run X)) x₂X (chord-diff pts u c ⊤ ne {proj₁ ib} {proj₁ ia} ∈⊤ ∈⊤ below above)

    Z⊆L : ∀ {x} → (∃ λ i → i Data.Fin.Subset.∈ ⊤ × lookup pts i ≡ x) → x ∈ (Z ++ x₁X ∷ x₂X ∷ [])
    Z⊆L (i , _ , refl) = ∈-++⁺ˡ (member Z i)

    E⁻ : ∀ {x} → x ∈ (x₁X ∷ x₂X ∷ []) → x ≡ c₁ ⊎ x ≡ c₂
    E⁻ {x} (here e) = [ (λ { (h , _) → inj₁ (trans e h) }) , (λ { (h , _) → inj₂ (trans e h) }) ]′ id
    E⁻ {x} (there (here e)) = [ (λ { (_ , h) → inj₂ (trans e h) }) , (λ { (_ , h) → inj₁ (trans e h) }) ]′ id

    E⁺ : ∀ {x} → (x ≡ c₁ ⊎ x ≡ c₂) → x ∈ (x₁X ∷ x₂X ∷ [])
    E⁺ {x} (inj₁ e) = [ (λ { (h , _) → here (trans e (sym h)) }) , (λ { (_ , h) → there (here (trans e (sym h))) }) ]′ id
    E⁺ {x} (inj₂ e) = [ (λ { (_ , h) → there (here (trans e (sym h))) }) , (λ { (h , _) → here (trans e (sym h)) }) ]′ id

    L⊆Z : ∀ {x} → x ∈ (Z ++ x₁X ∷ x₂X ∷ []) → (∃ λ i → i Data.Fin.Subset.∈ ⊤ × lookup pts i ≡ x) ⊎ (x ≡ c₁ ⊎ x ≡ c₂)
    L⊆Z {x} m = go (∈-++⁻ Z m)
      where go : x ∈ Z ⊎ x ∈ (x₁X ∷ x₂X ∷ []) → _
            go (inj₁ z) = let i , e = index Z z in inj₁ (i , ∈⊤ , e)
            go (inj₂ e) = inj₂ (E⁻ e)

  core : ∀ {N} (U : Vec Point N) (e₁ e₂ : Point) → e₁ ≡ x₁X → e₂ ≡ x₂X → Covers U (Z ++ e₁ ∷ e₂ ∷ []) →
    ∀ {K : Subset N} {i j : Fin N} → lookup U i ≡ e₂ → lookup U j ≡ e₁ →
    CutData (lookup U)
      (closedSide⁺ (V.map (edgeSign p q) U) (maskOf U (Z ++ e₁ ∷ e₂ ∷ [])) (maskOf U (e₁ ∷ e₂ ∷ [])))
      (closedSide⁻ (V.map (edgeSign p q) U) (maskOf U (Z ++ e₁ ∷ e₂ ∷ [])) (maskOf U (e₁ ∷ e₂ ∷ [])))
      (maskOf U (Z ++ e₁ ∷ e₂ ∷ []) ∪ maskOf U (e₁ ∷ e₂ ∷ [])) K (diff (lookup U i) (lookup U j))
  core U e₁ e₂ refl refl cov {K} {i} {j} ei ej =
    subst (λ v → CutData (lookup U)
        (closedSide⁺ v (maskOf U (Z ++ x₁X ∷ x₂X ∷ [])) (maskOf U (x₁X ∷ x₂X ∷ [])))
        (closedSide⁻ v (maskOf U (Z ++ x₁X ∷ x₂X ∷ [])) (maskOf U (x₁X ∷ x₂X ∷ [])))
        (maskOf U (Z ++ x₁X ∷ x₂X ∷ []) ∪ maskOf U (x₁X ∷ x₂X ∷ [])) K (diff (lookup U i) (lookup U j)))
      (VP.map-cong (signOf-orient p q) U)
      (cutData-on-list pts c₁ c₂ ⊤ (signOf (form u c)) U (Z ++ x₁X ∷ x₂X ∷ []) cov (x₁X ∷ x₂X ∷ [])
        (λ m → cov (∈-++⁺ʳ Z m)) Z⊆L L⊆Z E⁻ E⁺ cd (trans chord-eq (cong₂ diff (sym ei) (sym ej))))
