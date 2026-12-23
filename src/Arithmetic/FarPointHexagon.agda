{-# OPTIONS --safe --without-K #-}
-- The hexagon containing a square and two far points.
--
-- Eto, The Integers We Thought We Knew, Lemma A.6(d):
-- https://hexagonmath.org/pdf/2612.04265v1#page=44
--
-- For c ∈ ℚ², 0 < ρ < t and u = t − ρ, the hexagon H(c,ρ,t) is the polygon
-- from c + (−ρ,−ρ) with counterclockwise edges
--
--     up = (2ρ,0), (u,ρ), (−u,ρ)      lo = (−2ρ,0), (−u,−ρ), (u,−ρ).
--
-- Its vertices are the corners c + (±ρ,±ρ) and the far points c ± (t,0).
-- Theorem `box-in-hull` (Arithmetic.FarPointBox): the square lies in the hull of its corners.
-- Corollary `far-in-hull`: S ∪ {c − (t,0), c + (t,0)} lies in the hull of the
-- hexagon vertices whenever S lies in the square.
-- The perimeter is in Arithmetic.FarPointHexagonPer.

module Arithmetic.FarPointHexagon where

open import Arithmetic.FarPointBox using (module BoxHull)
open import Arithmetic.ConvexCalculus using (module Calc)
open import Arithmetic.ConvexSplit using (Point)
open import Arithmetic.ProjectionChain using (Polygon; Vec; Upper; Sorted; neg; vertices; vecSum; edges; cross)
open import Arithmetic.OrderedDomain using (OrderedDomain; module Lemmas)
open import Arithmetic.RationalOrderedDomain using (ℚ-domain)
open import Arithmetic.WalkTelescope using (QPlane)
open import Arithmetic.Zonogon using (∈L)
open import Data.List.Base using (List; []; _∷_; _++_; map)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Membership.Propositional.Properties using (∈-++⁻)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.List.Relation.Unary.AllPairs using (AllPairs; []; _∷_)
open import Data.Product.Base using (_,_; _×_; ∃)
open import Data.Rational.Base using (ℚ; 0ℚ; 1ℚ; 1/_; ≢-nonZero; _+_; _-_; _*_; -_; _≤_; _<_)
import Data.Rational.Properties as Q
open import Data.Rational.Tactic.RingSolver using (solve-∀)
open import Data.Sum.Base using (inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong; cong₂; subst)
open Calc QPlane using (Conv; gen; conv-mix; conv-mono)

private
  nonneg-eq : ∀ {x y} → 0ℚ ≤ y → x ≡ y → 0ℚ ≤ x
  nonneg-eq h e = subst (0ℚ ≤_) (sym e) h

  nn* : ∀ {a b} → 0ℚ ≤ a → 0ℚ ≤ b → 0ℚ ≤ a * b
  nn* = OrderedDomain.mul⁺ ℚ-domain

  nn+ : ∀ {a b} → 0ℚ ≤ a → 0ℚ ≤ b → 0ℚ ≤ a + b
  nn+ = Lemmas.add⁺ ℚ-domain

  neg-neg : ∀ v → neg (neg v) ≡ v
  neg-neg (a , b) = cong₂ _,_ (nn a) (nn b)
    where nn : ∀ x → - (- x) ≡ x
          nn = solve-∀

  cross-neg : ∀ x y → cross (neg x) (neg y) ≡ cross x y
  cross-neg (a , b) (c , d) = solve-∀′ a b c d
    where solve-∀′ : ∀ a b c d → (- a) * (- d) - (- b) * (- c) ≡ a * d - b * c
          solve-∀′ = solve-∀

  c12 : ∀ ρ u → cross (ρ + ρ , 0ℚ) (u , ρ) ≡ (ρ + ρ) * ρ
  c12 = λ ρ u → lem ρ u
    where lem : ∀ ρ u → (ρ + ρ) * ρ - 0ℚ * u ≡ (ρ + ρ) * ρ
          lem = solve-∀
  c13 : ∀ ρ u → cross (ρ + ρ , 0ℚ) (- u , ρ) ≡ (ρ + ρ) * ρ
  c13 = λ ρ u → lem ρ u
    where lem : ∀ ρ u → (ρ + ρ) * ρ - 0ℚ * (- u) ≡ (ρ + ρ) * ρ
          lem = solve-∀
  c23 : ∀ ρ u → cross (u , ρ) (- u , ρ) ≡ (u + u) * ρ
  c23 = λ ρ u → lem ρ u
    where lem : ∀ ρ u → u * ρ - ρ * (- u) ≡ (u + u) * ρ
          lem = solve-∀

module _ (ρ t : ℚ) (0<ρ : 0ℚ < ρ) (ρ<t : ρ < t) where
  u : ℚ
  u = t - ρ

  0<u : 0ℚ < u
  0<u = subst (_< t - ρ) (Q.+-inverseʳ ρ) (Q.+-monoˡ-< (- ρ) ρ<t)

  e₁ e₂ e₃ : Vec
  e₁ = ρ + ρ , 0ℚ
  e₂ = u , ρ
  e₃ = - u , ρ

  hexUp hexLo : List Vec
  hexUp = e₁ ∷ e₂ ∷ e₃ ∷ []
  hexLo = map neg hexUp

  private
    0≤ρ : 0ℚ ≤ ρ
    0≤ρ = Q.<⇒≤ 0<ρ
    0≤u′ : 0ℚ ≤ u
    0≤u′ = Q.<⇒≤ 0<u
    0<2ρ : 0ℚ < ρ + ρ
    0<2ρ = Q.<-≤-trans 0<ρ (Q.≤-trans (Q.≤-reflexive (sym (Q.+-identityʳ ρ))) (Q.+-monoʳ-≤ ρ 0≤ρ))
    s12 : Sorted e₁ e₂
    s12 = nonneg-eq (nn* (nn+ 0≤ρ 0≤ρ) 0≤ρ) (c12 ρ u)
    s13 : Sorted e₁ e₃
    s13 = nonneg-eq (nn* (nn+ 0≤ρ 0≤ρ) 0≤ρ) (c13 ρ u)
    s23 : Sorted e₂ e₃
    s23 = nonneg-eq (nn* (nn+ 0≤u′ 0≤u′) 0≤ρ) (c23 ρ u)

  up-upper : All Upper hexUp
  up-upper = inj₂ (refl , 0<2ρ) ∷ inj₁ 0<ρ ∷ inj₁ 0<ρ ∷ []

  up-sorted : AllPairs Sorted hexUp
  up-sorted = (s12 ∷ s13 ∷ []) ∷ (s23 ∷ []) ∷ [] ∷ []

  lo-upper : All (λ e → Upper (neg e)) hexLo
  lo-upper = AllP.map⁺ (All.map (λ {e} up → subst Upper (sym (neg-neg e)) up) up-upper)
    where import Data.List.Relation.Unary.All as All
          import Data.List.Relation.Unary.All.Properties as AllP

  lo-sorted : AllPairs Sorted hexLo
  lo-sorted = AP.map⁺ {R = Sorted} {f = neg} {xs = hexUp} mid
    where import Data.List.Relation.Unary.AllPairs.Properties as AP
          import Data.List.Relation.Unary.AllPairs as AP
          step : ∀ {x y} → Sorted x y → Sorted (neg x) (neg y)
          step {x} {y} s = subst (0ℚ ≤_) (sym (cross-neg x y)) s
          mid : AP.AllPairs (λ x y → Sorted (neg x) (neg y)) hexUp
          mid = AP.map (λ {x} {y} → step {x} {y}) up-sorted

  hexEdges : List Vec
  hexEdges = hexUp ++ hexLo

  hex-closed : vecSum hexEdges ≡ (0ℚ , 0ℚ)
  hex-closed = cong₂ _,_ (lx ρ u) (ly ρ)
    where
    lx : ∀ ρ u → (ρ + ρ) + (u + (- u + (- (ρ + ρ) + (- u + (- (- u) + 0ℚ))))) ≡ 0ℚ
    lx = solve-∀
    ly : ∀ ρ → 0ℚ + (ρ + (ρ + (- 0ℚ + (- ρ + (- ρ + 0ℚ))))) ≡ 0ℚ
    ly = solve-∀

  hexagon : Polygon
  hexagon = record
    { up = hexUp ; lo = hexLo
    ; up-upper = up-upper ; up-sorted = up-sorted
    ; lo-upper = lo-upper ; lo-sorted = lo-sorted
    ; closed = hex-closed }

------------------------------------------------------------------------
-- Vertices

module _ (cx cy ρ t : ℚ) (0<ρ : 0ℚ < ρ) (ρ<t : ρ < t) where
  SW SE NE NW L R : Vec
  SW = cx - ρ , cy - ρ
  SE = cx + ρ , cy - ρ
  NE = cx + ρ , cy + ρ
  NW = cx - ρ , cy + ρ
  L = cx - t , cy
  R = cx + t , cy

  hexVertices : List Vec
  hexVertices = vertices SW (hexEdges ρ t 0<ρ ρ<t)

  private
    X1 : ℚ
    X1 = (cx - ρ) + (ρ + ρ)
    X2 X3 X4 X5 : ℚ
    X2 = X1 + (t - ρ)
    X3 = X2 + (- (t - ρ))
    X4 = X3 + (- (ρ + ρ))
    X5 = X4 + (- (t - ρ))
    Y1 Y2 Y3 Y4 : ℚ
    Y1 = (cy - ρ) + 0ℚ
    Y2 = Y1 + ρ
    Y3 = Y2 + ρ
    Y4 = Y3 + (- 0ℚ)

    x1 : cx + ρ ≡ X1
    x1 = l cx ρ where
      l : ∀ cx ρ → cx + ρ ≡ (cx - ρ) + (ρ + ρ)
      l = solve-∀
    y1 : cy - ρ ≡ Y1
    y1 = l cy ρ where
      l : ∀ cy ρ → cy - ρ ≡ (cy - ρ) + 0ℚ
      l = solve-∀
    x2 : cx + t ≡ X2
    x2 = l cx ρ t where
      l : ∀ cx ρ t → cx + t ≡ ((cx - ρ) + (ρ + ρ)) + (t - ρ)
      l = solve-∀
    y2 : cy ≡ Y2
    y2 = l cy ρ where
      l : ∀ cy ρ → cy ≡ ((cy - ρ) + 0ℚ) + ρ
      l = solve-∀
    x3 : cx + ρ ≡ X3
    x3 = l cx ρ t where
      l : ∀ cx ρ t → cx + ρ ≡ (((cx - ρ) + (ρ + ρ)) + (t - ρ)) + (- (t - ρ))
      l = solve-∀
    y3 : cy + ρ ≡ Y3
    y3 = l cy ρ where
      l : ∀ cy ρ → cy + ρ ≡ (((cy - ρ) + 0ℚ) + ρ) + ρ
      l = solve-∀
    x4 : cx - ρ ≡ X4
    x4 = l cx ρ t where
      l : ∀ cx ρ t → cx - ρ ≡ ((((cx - ρ) + (ρ + ρ)) + (t - ρ)) + (- (t - ρ))) + (- (ρ + ρ))
      l = solve-∀
    y4 : cy + ρ ≡ Y4
    y4 = l cy ρ where
      l : ∀ cy ρ → cy + ρ ≡ ((((cy - ρ) + 0ℚ) + ρ) + ρ) + (- 0ℚ)
      l = solve-∀
    x5 : cx - t ≡ X5
    x5 = l cx ρ t where
      l : ∀ cx ρ t → cx - t ≡ (((((cx - ρ) + (ρ + ρ)) + (t - ρ)) + (- (t - ρ))) + (- (ρ + ρ))) + (- (t - ρ))
      l = solve-∀
    y5 : cy ≡ Y4 + (- ρ)
    y5 = l cy ρ where
      l : ∀ cy ρ → cy ≡ (((((cy - ρ) + 0ℚ) + ρ) + ρ) + (- 0ℚ)) + (- ρ)
      l = solve-∀

  SE∈ : SE ∈ hexVertices
  SE∈ = there (here (cong₂ _,_ x1 y1))
  R∈ : R ∈ hexVertices
  R∈ = there (there (here (cong₂ _,_ x2 y2)))
  NE∈ : NE ∈ hexVertices
  NE∈ = there (there (there (here (cong₂ _,_ x3 y3))))
  NW∈ : NW ∈ hexVertices
  NW∈ = there (there (there (there (here (cong₂ _,_ x4 y4)))))
  L∈ : L ∈ hexVertices
  L∈ = there (there (there (there (there (here (cong₂ _,_ x5 y5))))))
  SW∈ : SW ∈ hexVertices
  SW∈ = here refl

  open BoxHull hexVertices cx cy ρ 0<ρ SW∈ SE∈ NW∈ NE∈ public

  -- Corollary: the square and the two far points lie in the hull of the hexagon.
  far-in-hull : ∀ (S : List Vec) → (∀ {x y} → (x , y) ∈ S → (cx - ρ ≤ x × x ≤ cx + ρ) × (cy - ρ ≤ y × y ≤ cy + ρ)) →
    ∀ {z} → z ∈ S ++ L ∷ R ∷ [] → Conv (∈L hexVertices) z
  far-in-hull S inbox {z} m with ∈-++⁻ S m
  far-in-hull S inbox {x , y} m | inj₁ mS with inbox mS
  ... | (lx , ux) , (ly , uy) = box-in-hull x y lx ux ly uy
  far-in-hull S inbox m | inj₂ (here refl) = gen L∈
  far-in-hull S inbox m | inj₂ (there (here refl)) = gen R∈
