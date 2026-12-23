{-# OPTIONS --safe --without-K #-}
-- The cut-off walk of a sorted polygon rotation, closed by its chord, is a
-- rotation of a polygon.
--
-- Let T be the `t-ordered-rotation` of a polygon P in direction u
-- (Arithmetic.ClipRotateSorted) and X a cut of its walk D ++ U
-- (Arithmetic.ClipDecomp). With ch = Σ run X (Arithmetic.ClipPerimeter) the
-- closed cut-off walk is run X ++ neg ch ∷ [].
--
-- Theorem `cut-polygon`. There are a polygon Q and lists c, d with
-- edges Q ≡ c ++ d and dropZero (run X ++ neg ch ∷ []) ≡ d ++ c.
--
-- Proof. By `cut-blocks` (Arithmetic.ClipPolygonClipped), D = D₁ ++ ed ∷ D₃′
-- and U = U₀ ++ ed′ ∷ U₃, and the middle run is D₃′ ++ U₀. So
--
--     neg ch ∷ run X = D′ ++ U′,  D′ = neg ch ∷ (1−t)ed ∷ D₃′,  U′ = U₀ ++ s·ed′ ∷ [].
--
-- D′ is falling: ⟨u,neg ch⟩ = 0. U′ is rising. Both are pairwise sorted: neg ch
-- precedes every falling edge x because cross (neg ch) x = cross x ch ≥ 0
-- (Arithmetic.ClipChordRotated). neg ch is DOrd-minimal because ⟨v,neg ch⟩ ≤ 0.
-- Arithmetic.ClipPolygonize.polygonize₀ gives the rotation of neg ch ∷ run X,
-- and `rotate-front` moves neg ch to the end.
module Arithmetic.ClipPolygonCut where

open import Arithmetic.ClipChordPosition using (along; chord-perp; cut-norm-pos)
open import Arithmetic.ClipChordRotated using (rotated-chord-side; rotated-chord-position)
open import Arithmetic.ClipArcsArith using (vd-neg; dot-neg)
open import Arithmetic.ClipDecomp using (Cut)
open import Arithmetic.ClipPerimeter using (run)
open import Arithmetic.ClipPolygonClipped
open import Arithmetic.ClipPolygonize using (polygonize₀; rotate-front)
open import Arithmetic.ClipRotate using (Rotation)
open import Arithmetic.ClipRotateSorted as CRS using (TOrderedRotation; SortedRotation)
open import Arithmetic.ClipZeroOrder using (vd; UOrd; DOrd; ZeroOrder)
open import Arithmetic.ConvexSplit using (add; scale)
open import Arithmetic.PolygonNormalize using (dropZero)
open import Arithmetic.PolygonRotate using (normalise-hull; normalise-hull⁻)
open import Arithmetic.ProjectionChain using (vertices)
open import Arithmetic.WalkTelescope using (QPlane)
open import Arithmetic.ConvexCalculus
open import Arithmetic.Zonogon using (∈L)
open import Data.List.Relation.Binary.Permutation.Propositional using (_↭_; ↭-reflexive)
import Data.List.Relation.Binary.Permutation.Propositional as Perm
open import Data.List.Relation.Binary.Permutation.Propositional.Properties using (++-comm)
open import Arithmetic.PolygonPerimeter using (sumV; sumV-++)
open import Arithmetic.ProjectionChain using (Vec; Polygon; edges; dot; cross; Sorted; neg)
open import Data.Empty using (⊥-elim)
open import Data.List.Base using (List; []; _∷_; _++_)
open import Data.List.Properties using (++-assoc; ++-cancelˡ; ++-cancelʳ; ∷-injectiveʳ)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
import Data.List.Relation.Unary.All as All
import Data.List.Relation.Unary.All.Properties as All
open import Data.List.Relation.Unary.AllPairs using (AllPairs; []; _∷_)
import Data.List.Relation.Unary.AllPairs.Properties as AP
open import Data.Product.Base using (_×_; _,_; ∃; proj₁; proj₂)
open import Data.Rational.Base using (ℚ; 0ℚ; 1ℚ; _+_; _-_; _*_; -_; _≤_; _<_)
import Data.Rational.Properties as Q
open import Data.Rational.Tactic.RingSolver using (solve-∀)
open Calc QPlane using (Conv; conv-mono)

open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst)

------------------------------------------------------------------------
-- Arithmetic of the negated chord and of scaled edges

private
  cross-neg : ∀ x y → cross (neg x) y ≡ cross y x
  cross-neg (x₁ , x₂) (y₁ , y₂) = lem x₁ x₂ y₁ y₂
    where
    lem : ∀ x₁ x₂ y₁ y₂ → (- x₁) * y₂ - (- x₂) * y₁ ≡ y₁ * x₂ - y₂ * x₁
    lem = solve-∀

  add-neg : ∀ a → add (neg a) a ≡ (0ℚ , 0ℚ)
  add-neg (a₁ , a₂) = cong₂ _,_ (Q.+-inverseˡ a₁) (Q.+-inverseˡ a₂)

  -- the first argument scaled
  dord-scale-l : ∀ {u e y k} → 0ℚ ≤ k → DOrd u e y → DOrd u (scale k e) y
  dord-scale-l {u} {e} {y} {k} 0≤k d dx dy vx vy =
    let 0<k , 0<ve = factors⁺ 0≤k (subst (0ℚ <_) (vd-scale u k e) vx)
    in d (pos-zero 0<k (trans (sym (dot-scale u k e)) dx)) dy 0<ve vy

  -- the second argument scaled
  uord-scale-r : ∀ {u x e k} → 0ℚ ≤ k → UOrd u x e → UOrd u x (scale k e)
  uord-scale-r {u} {x} {e} {k} 0≤k d dx dy vx vy =
    let 0<k , 0<ve = factors⁺ 0≤k (subst (0ℚ <_) (vd-scale u k e) vy)
    in d dx (pos-zero 0<k (trans (sym (dot-scale u k e)) dy)) vx 0<ve

  add-zeroʳ : ∀ v → add v (0ℚ , 0ℚ) ≡ v
  add-zeroʳ (a , b) = cong₂ _,_ (Q.+-identityʳ a) (Q.+-identityʳ b)

  -- The cut-off walk closed by its chord has edge sum zero.
  closed-cut : ∀ es → sumV (es ++ neg (sumV es) ∷ []) ≡ (0ℚ , 0ℚ)
  closed-cut es = trans (sumV-++ es (neg (sumV es) ∷ []))
    (trans (cong (add (sumV es)) (add-zeroʳ (neg (sumV es)))) (trans (add-comm′ (sumV es) (neg (sumV es))) (add-neg (sumV es))))
    where
    add-comm′ : ∀ v w → add v w ≡ add w v
    add-comm′ (a , b) (c , d) = cong₂ _,_ (Q.+-comm a c) (Q.+-comm b d)

module _ {P : Polygon} {u : Vec} (T : TOrderedRotation P u) where
  private
    S = TOrderedRotation.sorted T
    R = SortedRotation.base S
    Z = TOrderedRotation.zeros T

  -- Theorem. The cut-off walk closed by its chord, without zero edges, is a
  -- rotation of a polygon.
  cut-polygon : ∀ {c p₀} (X : Cut u c p₀ (Rotation.D R) (Rotation.U R)) →
    ∃ λ (Q : Polygon) → ∃ λ c′ → ∃ λ d′ →
      edges Q ≡ c′ ++ d′ × dropZero (run X ++ neg (sumV (run X)) ∷ []) ≡ d′ ++ c′
  cut-polygon {c} {p₀} X = body (cut-blocks X (Rotation.falling R) (Rotation.rising R))
    where
    open Cut X

    ch : Vec
    ch = sumV (run X)

    Result : Set
    Result = ∃ λ (Q : Polygon) → ∃ λ c′ → ∃ λ d′ →
      edges Q ≡ c′ ++ d′ × dropZero (run X ++ neg ch ∷ []) ≡ d′ ++ c′

    0≤1-t : 0ℚ ≤ 1ℚ - t
    0≤1-t = 0≤1-s t≤1

    finish : ∀ (Q : Polygon) (c′ d′ : List Vec) →
      edges Q ≡ c′ ++ d′ → dropZero (neg ch ∷ run X) ≡ d′ ++ c′ → Result
    finish Q c′ d′ e₁ e₂ =
      let c″ , d″ , e₃ , e₄ = rotate-front (neg ch) (run X) c′ d′ e₂
      in Q , c″ , d″ , trans e₁ e₃ , e₄

    body : (∃ λ D₃′ → ∃ λ U₀ → Rotation.D R ≡ D₁ ++ ed ∷ D₃′ × Rotation.U R ≡ U₀ ++ ed′ ∷ U₃) → Result
    body (D₃′ , U₀ , eqD , eqU) = go (polygonize₀ u D′ U′ (cut-norm-pos X) fD′ rU′ sD′ oD′ sU′ oU′ cl)
      where
      D₀ D′ U′ : List Vec
      D₀ = scale (1ℚ - t) ed ∷ D₃′
      D′ = neg ch ∷ D₀
      U′ = U₀ ++ scale s ed′ ∷ []

      -- the middle run
      mid : D₃ ++ U₁ ≡ D₃′ ++ U₀
      mid = sym (++-cancelʳ (ed′ ∷ U₃) (D₃′ ++ U₀) (D₃ ++ U₁)
        (trans (++-assoc D₃′ U₀ (ed′ ∷ U₃))
          (∷-injectiveʳ (++-cancelˡ D₁ _ _
            (trans (sym (++-assoc D₁ (ed ∷ D₃′) (U₀ ++ ed′ ∷ U₃)))
              (trans (sym (cong₂ _++_ eqD eqU)) edges-eq))))))

      listeq : D′ ++ U′ ≡ neg ch ∷ run X
      listeq = cong (λ z → neg ch ∷ scale (1ℚ - t) ed ∷ z)
        (sym (trans (cong (_++ scale s ed′ ∷ []) mid) (++-assoc D₃′ U₀ (scale s ed′ ∷ []))))

      cl : sumV (D′ ++ U′) ≡ (0ℚ , 0ℚ)
      cl = trans (cong sumV listeq) (add-neg ch)

      go : (∃ λ (Q : Polygon) → ∃ λ c′ → ∃ λ d′ → edges Q ≡ c′ ++ d′ × dropZero (D′ ++ U′) ≡ d′ ++ c′) → Result
      go (Q , c′ , d′ , e₁ , e₂) = finish Q c′ d′ e₁ (trans (cong (λ z → dropZero z) (sym listeq)) e₂)

      -- the chord
      dneg : dot u (neg ch) ≡ 0ℚ
      dneg = trans (dot-neg u ch) (cong -_ (chord-perp X))
      vneg : vd u (neg ch) ≤ 0ℚ
      vneg = subst (_≤ 0ℚ) (sym (vd-neg u ch)) (Q.neg-antimono-≤ (rotated-chord-side T X) )

      -- falling and rising edges
      fallD : All (λ e → dot u e ≤ 0ℚ) (D₁ ++ ed ∷ D₃′)
      fallD = subst (All (λ e → dot u e ≤ 0ℚ)) eqD (Rotation.falling R)
      riseU : All (λ e → 0ℚ ≤ dot u e) (U₀ ++ ed′ ∷ U₃)
      riseU = subst (All (λ e → 0ℚ ≤ dot u e)) eqU (Rotation.rising R)
      fedD : dot u ed ≤ 0ℚ × All (λ e → dot u e ≤ 0ℚ) D₃′
      fedD = head≤′ {u} {ed} {D₃′} (All.++⁻ʳ D₁ fallD)
      red′ : 0ℚ ≤ dot u ed′ × All (λ e → 0ℚ ≤ dot u e) U₃
      red′ = head≥′ {u} {ed′} {U₃} (All.++⁻ʳ U₀ riseU)

      fD₀ : All (λ e → dot u e ≤ 0ℚ) D₀
      fD₀ = fall-scale {u} {ed} {1ℚ - t} 0≤1-t (proj₁ fedD) ∷ proj₂ fedD
      fD′ : All (λ e → dot u e ≤ 0ℚ) D′
      fD′ = Q.≤-reflexive dneg ∷ fD₀
      rU′ : All (λ e → 0ℚ ≤ dot u e) U′
      rU′ = All.++⁺ (All.++⁻ˡ U₀ riseU) (rise-scale {u} {ed′} {s} s≥0 (proj₁ red′) ∷ [])

      -- order within D₀ and U′
      sDp = ap-cat {R = Sorted} D₁ (ed ∷ D₃′) (subst (AllPairs Sorted) eqD (SortedRotation.D-sorted S))
      hD = head-pairs {Sorted} {ed} {D₃′} (proj₁ (proj₂ sDp))
      sD₀ : AllPairs Sorted D₀
      sD₀ = All.map (λ {y} h → sorted-scale-l {1ℚ - t} ed y 0≤1-t h) (proj₁ hD) ∷ proj₂ hD

      oDp = ap-cat {R = DOrd u} D₁ (ed ∷ D₃′) (subst (AllPairs (DOrd u)) eqD (ZeroOrder.D-zero Z))
      hD′ = head-pairs {DOrd u} {ed} {D₃′} (proj₁ (proj₂ oDp))
      oD₀ : AllPairs (DOrd u) D₀
      oD₀ = All.map (λ {y} h → dord-scale-l {u} {ed} {y} {1ℚ - t} 0≤1-t h) (proj₁ hD′) ∷ proj₂ hD′

      chD₀ : All (λ x → Sorted (neg ch) x) D₀
      chD₀ = All.map (λ {x} g → subst (0ℚ ≤_) (sym (cross-neg ch x)) (proj₁ (rotated-chord-position T X) x g)) fD₀

      sD′ : AllPairs Sorted D′
      sD′ = chD₀ ∷ sD₀
      oD′ : AllPairs (DOrd u) D′
      oD′ = All.universal (λ y dx dy vx vy → Q.≤⇒≯ vneg vx) D₀ ∷ oD₀

      sUp = ap-cat {R = Sorted} U₀ (ed′ ∷ U₃) (subst (AllPairs Sorted) eqU (SortedRotation.U-sorted S))
      sU′ : AllPairs Sorted U′
      sU′ = AP.++⁺ (proj₁ sUp) ([] ∷ [])
        (All.map (λ {x} h → sorted-scale-r {s} x ed′ s≥0 (head-all {Sorted} {x} {ed′} {U₃} h) ∷ []) (proj₂ (proj₂ sUp)))

      oUp = ap-cat {R = UOrd u} U₀ (ed′ ∷ U₃) (subst (AllPairs (UOrd u)) eqU (ZeroOrder.U-zero Z))
      oU′ : AllPairs (UOrd u) U′
      oU′ = AP.++⁺ (proj₁ oUp) ([] ∷ [])
        (All.map (λ {x} h → uord-scale-r {u} {x} {ed′} {s} s≥0 (head-all {UOrd u} {x} {ed′} {U₃} h) ∷ []) (proj₂ (proj₂ oUp)))

  -- Theorem. A polygon Q with the edges of the closed cut-off walk (up to zero
  -- edges) and the same vertex hull, from any start point p.
  cut-polygon-hull : ∀ {c p₀} (X : Cut u c p₀ (Rotation.D R) (Rotation.U R)) (p : Vec) →
    ∃ λ (Q : Polygon) → ∃ λ (q : Vec) → edges Q ↭ dropZero (run X ++ neg (sumV (run X)) ∷ []) ×
      (∀ {x} → Conv (∈L (vertices p (run X ++ neg (sumV (run X)) ∷ []))) x → Conv (∈L (vertices q (edges Q))) x) ×
      (∀ {x} → Conv (∈L (vertices q (edges Q))) x → Conv (∈L (vertices p (run X ++ neg (sumV (run X)) ∷ []))) x)
  cut-polygon-hull {p₀ = p₀} X p = finish (cut-polygon X)
    where
    finish : (∃ λ (Q : Polygon) → ∃ λ c′ → ∃ λ d′ → edges Q ≡ c′ ++ d′ × dropZero (run X ++ neg (sumV (run X)) ∷ []) ≡ d′ ++ c′) →
      ∃ λ (Q : Polygon) → ∃ λ (q : Vec) → edges Q ↭ dropZero (run X ++ neg (sumV (run X)) ∷ []) ×
        (∀ {x} → Conv (∈L (vertices p (run X ++ neg (sumV (run X)) ∷ []))) x → Conv (∈L (vertices q (edges Q))) x) ×
        (∀ {x} → Conv (∈L (vertices q (edges Q))) x → Conv (∈L (vertices p (run X ++ neg (sumV (run X)) ∷ []))) x)
    finish (Q , c′ , d′ , e₁ , e₂) =
      Q , (proj₁ p + proj₁ (sumV d′) , proj₂ p + proj₂ (sumV d′)) ,
      Perm.trans (↭-reflexive e₁) (Perm.trans (++-comm c′ d′) (↭-reflexive (sym e₂))) ,
      conv-mono (λ {x} m → normalise-hull p _ d′ c′ Q (closed-cut (run X)) e₂ (sym e₁) m) ,
      conv-mono (λ {x} m → normalise-hull⁻ p _ d′ c′ Q (closed-cut (run X)) e₂ (sym e₁) m)
