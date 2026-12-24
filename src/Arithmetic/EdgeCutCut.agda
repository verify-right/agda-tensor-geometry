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
import Arithmetic.CutCrossingsOrdered as CCO
import Arithmetic.CutDataCrossings as CDC
open import Arithmetic.CutData using (CutData)
open import Arithmetic.CutDataCrossings using (chord-diff)
open import Arithmetic.CutDataOnList using (cutData-on-list)
open import Arithmetic.CutMasks using (Sign; closedSide⁺; closedSide⁻; meet)
open import Arithmetic.CutSeamSites using (signOf; seam-mask)
open import Arithmetic.EdgeCutCrossingsOrdered using (module Setup; crossings-ordered; ordered-x₁; ordered-x₂)
open import Arithmetic.EdgeCutGeometry using (Crossings; edgeSign; mk-cut)
open import Arithmetic.EdgeCutLine using (index; member; hull-sites; module Chord)
open import Arithmetic.EdgeCutSign using (signOf-orient)
open import Arithmetic.Orientation using (orient)
open import Arithmetic.PlanarHull using (InHull)
open import Arithmetic.PointCutFlatten using (Covers)
open import Arithmetic.PointUniverse using (maskOf)
open import Arithmetic.PolygonPerimeter using (sumV)
open import Arithmetic.ProjectionChain using (dot)
open import Arithmetic.SeamCrossings using (form)
open import Arithmetic.SegmentEndpoints using (Seg)
open import Data.Empty using (⊥)
open import Data.Fin.Base using (Fin)
open import Data.Fin.Subset using (Subset; ⊤; Nonempty; _∪_; outside)
import Data.Fin.Subset
open import Data.Fin.Subset.Properties using (∈⊤)
open import Data.List.Base using (List; []; _∷_; _++_; length)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Membership.Propositional.Properties using (∈-++⁺ˡ; ∈-++⁺ʳ; ∈-++⁻)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Nat.Base using (ℕ; _+_)
open import Data.Product.Base using (_×_; _,_; ∃; proj₁; proj₂)
open import Data.Rational.Base using (ℚ; 0ℚ; _<_)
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

-- The transfer for arbitrary points c₁, c₂ and x₁, x₂ that agree up to order, and arbitrary sign functions.
-- Stated apart from the crossings, whose definitions are large, so that these are not unfolded.
module Reorder {n : ℕ} (pts : Vec Point n) (M : Subset n) (Z : List Point)
  (M⊆Z : ∀ {x} → (∃ λ i → i Data.Fin.Subset.∈ M × lookup pts i ≡ x) → x ∈ Z)
  (Z⊆M : ∀ {x} → x ∈ Z → ∃ λ i → i Data.Fin.Subset.∈ M × lookup pts i ≡ x) (c₁ c₂ x₁ x₂ : Point)
  (id : (x₁ ≡ c₁ × x₂ ≡ c₂) ⊎ (x₁ ≡ c₂ × x₂ ≡ c₁)) (s s′ : Point → Sign) (s≗s′ : ∀ x → s x ≡ s′ x) where

  private
    qs = c₁ V.∷ c₂ V.∷ V.[]
    Z′ : Subset (n + 2)
    Z′ = M V.++ V.replicate 2 outside

    Z⊆L : ∀ {x} → (∃ λ i → i Data.Fin.Subset.∈ M × lookup pts i ≡ x) → x ∈ (Z ++ x₁ ∷ x₂ ∷ [])
    Z⊆L s = ∈-++⁺ˡ (M⊆Z s)

    E⁻ : ∀ {x} → x ∈ (x₁ ∷ x₂ ∷ []) → x ≡ c₁ ⊎ x ≡ c₂
    E⁻ {x} (here e) = [ (λ { (h , _) → inj₁ (trans e h) }) , (λ { (h , _) → inj₂ (trans e h) }) ]′ id
    E⁻ {x} (there (here e)) = [ (λ { (_ , h) → inj₂ (trans e h) }) , (λ { (_ , h) → inj₁ (trans e h) }) ]′ id

    E⁺ : ∀ {x} → (x ≡ c₁ ⊎ x ≡ c₂) → x ∈ (x₁ ∷ x₂ ∷ [])
    E⁺ {x} (inj₁ e) = [ (λ { (h , _) → here (trans e (sym h)) }) , (λ { (_ , h) → there (here (trans e (sym h))) }) ]′ id
    E⁺ {x} (inj₂ e) = [ (λ { (_ , h) → there (here (trans e (sym h))) }) , (λ { (h , _) → here (trans e (sym h)) }) ]′ id

    L⊆Z : ∀ {x} → x ∈ (Z ++ x₁ ∷ x₂ ∷ []) → (∃ λ i → i Data.Fin.Subset.∈ M × lookup pts i ≡ x) ⊎ (x ≡ c₁ ⊎ x ≡ c₂)
    L⊆Z {x} m = go (∈-++⁻ Z m)
      where go : x ∈ Z ⊎ x ∈ (x₁ ∷ x₂ ∷ []) → _
            go (inj₁ z) = inj₁ (Z⊆M z)
            go (inj₂ e) = inj₂ (E⁻ e)

  reorder : ∀ {K′ : Subset (n + 2)} {ch : Point} →
    CutData (lookup (pts V.++ qs)) (closedSide⁺ (V.map s (pts V.++ qs)) Z′ (seam-mask pts qs))
      (closedSide⁻ (V.map s (pts V.++ qs)) Z′ (seam-mask pts qs)) (Z′ ∪ seam-mask pts qs) K′ ch →
    ch ≡ diff x₂ x₁ →
    ∀ {N} (U : Vec Point N) (e₁ e₂ : Point) → e₁ ≡ x₁ → e₂ ≡ x₂ → Covers U (Z ++ e₁ ∷ e₂ ∷ []) →
    ∀ {K : Subset N} {i j : Fin N} → lookup U i ≡ e₂ → lookup U j ≡ e₁ →
    CutData (lookup U)
      (closedSide⁺ (V.map s′ U) (maskOf U (Z ++ e₁ ∷ e₂ ∷ [])) (maskOf U (e₁ ∷ e₂ ∷ [])))
      (closedSide⁻ (V.map s′ U) (maskOf U (Z ++ e₁ ∷ e₂ ∷ [])) (maskOf U (e₁ ∷ e₂ ∷ [])))
      (maskOf U (Z ++ e₁ ∷ e₂ ∷ []) ∪ maskOf U (e₁ ∷ e₂ ∷ [])) K (diff (lookup U i) (lookup U j))
  reorder cd chord-eq U e₁ e₂ refl refl cov {K} {i} {j} ei ej =
    subst (λ v → CutData (lookup U)
        (closedSide⁺ v (maskOf U (Z ++ x₁ ∷ x₂ ∷ [])) (maskOf U (x₁ ∷ x₂ ∷ [])))
        (closedSide⁻ v (maskOf U (Z ++ x₁ ∷ x₂ ∷ [])) (maskOf U (x₁ ∷ x₂ ∷ [])))
        (maskOf U (Z ++ x₁ ∷ x₂ ∷ []) ∪ maskOf U (x₁ ∷ x₂ ∷ [])) K (diff (lookup U i) (lookup U j)))
      (VP.map-cong s≗s′ U)
      (cutData-on-list pts c₁ c₂ M s U (Z ++ x₁ ∷ x₂ ∷ []) cov (x₁ ∷ x₂ ∷ [])
        (λ m → cov (∈-++⁺ʳ Z m)) Z⊆L L⊆Z E⁻ E⁺ cd (trans chord-eq (cong₂ diff (sym ei) (sym ej))))

-- The transfer for the cut of the polygon of Z along an arbitrary line ⟨u,·⟩ = c. The sites pts, their mask M,
-- the direction u, the level c and the two strict inequalities are variables, so that they are not unfolded when the types below are compared.
module AtCut {n : ℕ} (pts : Vec Point n) (M : Subset n) (Z : List Point)
  (M⊆Z : ∀ {x} → (∃ λ i → i Data.Fin.Subset.∈ M × lookup pts i ≡ x) → x ∈ Z)
  (Z⊆M : ∀ {x} → x ∈ Z → ∃ λ i → i Data.Fin.Subset.∈ M × lookup pts i ≡ x)
  (u : Point) (c : ℚ) (ne : Nonempty M) {i j : Fin n} (mi : i Data.Fin.Subset.∈ M) (mj : j Data.Fin.Subset.∈ M)
  (below : dot u (lookup pts i) < c) (above : c < dot u (lookup pts j)) where

  private
    module CO = CCO pts u c M ne {i} {j} mi mj below above
    open CO using (x₁X; x₂X; c₁; c₂; identification; X)

    chord-eq : sumV (run X) ≡ diff x₂X x₁X
    chord-eq = add-diff x₁X (sumV (run X)) x₂X (chord-diff pts u c M ne {i} {j} mi mj below above)

  at-cut : (c₁ ≡ c₂ → ⊥) → (s′ : Point → Sign) → (∀ x → signOf (form u c) x ≡ s′ x) →
    ∀ {N} (U : Vec Point N) (e₁ e₂ : Point) → e₁ ≡ x₁X → e₂ ≡ x₂X → Covers U (Z ++ e₁ ∷ e₂ ∷ []) →
    ∀ {K : Subset N} {i j : Fin N} → lookup U i ≡ e₂ → lookup U j ≡ e₁ →
    CutData (lookup U)
      (closedSide⁺ (V.map s′ U) (maskOf U (Z ++ e₁ ∷ e₂ ∷ [])) (maskOf U (e₁ ∷ e₂ ∷ [])))
      (closedSide⁻ (V.map s′ U) (maskOf U (Z ++ e₁ ∷ e₂ ∷ [])) (maskOf U (e₁ ∷ e₂ ∷ [])))
      (maskOf U (Z ++ e₁ ∷ e₂ ∷ []) ∪ maskOf U (e₁ ∷ e₂ ∷ [])) K (diff (lookup U i) (lookup U j))
  at-cut nc s′ s≗s′ = Reorder.reorder pts M Z M⊆Z Z⊆M c₁ c₂ x₁X x₂X (identification nc) (signOf (form u c)) s′ s≗s′
    (CDC.cutData-of-crossings pts u c M ne {i} {j} mi mj below above) chord-eq

module _ (p q : Point) (Z : List Point) {a b : Point} (a∈ : a ∈ Z) (a⁺ : 0ℚ < orient p q a)
  (b∈ : b ∈ Z) (b⁻ : orient p q b < 0ℚ)
  (ip : InHull Z p) (iq : InHull Z q) (p≢q : p ≡ q → ⊥) where

  private
    module S = Setup p q Z a∈ a⁺ b∈ b⁻
    open S using (pts; u; c; ne; ia; ib; below; above; off)
    open S.CO using (x₁X; x₂X; c₁; c₂)
    module A = AtCut pts ⊤ Z (λ { (i , _ , refl) → member Z i }) (λ z → proj₁ (index Z z) , ∈⊤ , proj₂ (index Z z))
      u c ne {proj₁ ib} {proj₁ ia} ∈⊤ ∈⊤ below above

    chordC : ∀ {x} → InHull Z x → orient p q x ≡ 0ℚ → Seg c₁ c₂ x
    chordC h l = CDC.line-chord pts u c ⊤ ne {proj₁ ib} {proj₁ ia} ∈⊤ ∈⊤ below above (hull-sites Z h) (off l)

    nc : c₁ ≡ c₂ → ⊥
    nc = Chord.distinct p q Z c₁ c₂ chordC ip iq p≢q

  core : ∀ {N} (U : Vec Point N) (e₁ e₂ : Point) → e₁ ≡ x₁X → e₂ ≡ x₂X → Covers U (Z ++ e₁ ∷ e₂ ∷ []) →
    ∀ {K : Subset N} {i j : Fin N} → lookup U i ≡ e₂ → lookup U j ≡ e₁ →
    CutData (lookup U)
      (closedSide⁺ (V.map (edgeSign p q) U) (maskOf U (Z ++ e₁ ∷ e₂ ∷ [])) (maskOf U (e₁ ∷ e₂ ∷ [])))
      (closedSide⁻ (V.map (edgeSign p q) U) (maskOf U (Z ++ e₁ ∷ e₂ ∷ [])) (maskOf U (e₁ ∷ e₂ ∷ [])))
      (maskOf U (Z ++ e₁ ∷ e₂ ∷ []) ∪ maskOf U (e₁ ∷ e₂ ∷ [])) K (diff (lookup U i) (lookup U j))
  core = A.at-cut nc (edgeSign p q) (signOf-orient p q)
