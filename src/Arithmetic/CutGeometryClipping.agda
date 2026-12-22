{-# OPTIONS --safe --without-K #-}
-- The crossing of a point of Hull Gen⁺ with a point of Hull Gen⁻ lies in
-- Hull Gen⁺ (central projection), and the clipped hull is Hull Gen⁺.
--
-- Gen⁺ (Gen⁻) are the retained points with f ≥ 0 (f ≤ 0) and the pairwise
-- crossings, as in Arithmetic.CutGeometryClip. The weighted crossing of
-- y ∈ Hull Gen⁺ and z ∈ Hull Gen⁻ with f z < 0 is
--   (−f z · y + f y · z) / (f y − f z).
-- `cp-right` proves it lies in Hull Gen⁺ when y is a generator with
-- f y > 0, by induction on z (`cross-mix` handles the step; for a pair of
-- retained points the crossing is a generator). `cp-left` then inducts on y.
module Arithmetic.CutGeometryClipping where

open import Arithmetic.ConvexSplit using (Point; Split; split; scale; add; module Blend)
open import Arithmetic.ProjectionBlend using (AffineForm; module Projection)
open import Arithmetic.CutGeometry
open import Arithmetic.CutGeometryAuto using (neg; eval-neg)
open import Arithmetic.CutGeometryClip
open import Arithmetic.CutGeometryCross
open import Arithmetic.CutGeometryDecomp
open import Arithmetic.CutGeometryDual using (hull-lo; hull-hi)
open import Arithmetic.CutIntersection using (module Cut)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.List.Base using (List)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.Product.Base using (_×_; _,_; ∃; proj₁; proj₂)
open import Data.Rational.Base using (ℚ; 0ℚ; 1ℚ; _+_; _*_; -_; _≤_; _<_)
import Data.Rational.Properties as Q
open import Data.Rational.Tactic.RingSolver using (solve-∀)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Relation.Binary.Definitions using (tri<; tri≈; tri>)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong; cong₂; trans; sym; subst)

private
  neg-pos : ∀ {a} → a < 0ℚ → 0ℚ < - a
  neg-pos = Q.neg-antimono-<

  pos-sum : ∀ {m n} → 0ℚ ≤ m → 0ℚ < n → 0ℚ < m + n
  pos-sum {m} {n} 0≤m 0<n = Q.<-≤-trans 0<n
    (Q.≤-trans (Q.≤-reflexive (sym (Q.+-identityˡ n))) (Q.+-monoˡ-≤ n 0≤m))

  neg-mix : ∀ u v a b → - (u * a + v * b) ≡ u * (- a) + v * (- b)
  neg-mix = solve-∀

module _ (f : AffineForm) (V′ : List Point) where
  private
    ef = AffineForm.eval f
    G⁺ = Gen⁺ f V′

  Gen⁻ : Point → Set
  Gen⁻ x = (x ∈ V′ × ef x ≤ 0ℚ) ⊎ Cross f V′ x

  cross-zero : ∀ {x} → Cross f V′ x → ef x ≡ 0ℚ
  cross-zero (u , v , mu , mv , p , q , refl) = Cut.on-line f p q

  gen⁺-nn : ∀ {g} → G⁺ g → 0ℚ ≤ ef g
  gen⁺-nn (inj₁ (_ , p)) = p
  gen⁺-nn (inj₂ c) = Q.≤-reflexive (sym (cross-zero c))

  gen⁻-np : ∀ {g} → Gen⁻ g → ef g ≤ 0ℚ
  gen⁻-np (inj₁ (_ , p)) = p
  gen⁻-np (inj₂ c) = Q.≤-reflexive (cross-zero c)

  hull-nn : ∀ {x} → Hull G⁺ x → 0ℚ ≤ ef x
  hull-nn = hull-lo f gen⁺-nn

  hull-np : ∀ {x} → Hull Gen⁻ x → ef x ≤ 0ℚ
  hull-np = hull-hi f gen⁻-np

  zero⁻⁺ : ∀ {g} → Gen⁻ g → ef g ≡ 0ℚ → G⁺ g
  zero⁻⁺ (inj₁ (m , _)) e = inj₁ (m , Q.≤-reflexive (sym e))
  zero⁻⁺ (inj₂ c) e = inj₂ c

  retained⁺ : ∀ {g} → G⁺ g → 0ℚ < ef g → g ∈ V′
  retained⁺ (inj₁ (m , _)) _ = m
  retained⁺ (inj₂ c) 0<α = ⊥-elim (Q.<-irrefl (sym (cross-zero c)) 0<α)

  retained⁻ : ∀ {h} → Gen⁻ h → ef h < 0ℚ → h ∈ V′
  retained⁻ (inj₁ (m , _)) _ = m
  retained⁻ (inj₂ c) h<0 = ⊥-elim (Q.<-irrefl (cross-zero c) h<0)

  cut-X : ∀ {p q} (a : 0ℚ < ef p) (b : ef q < 0ℚ) → IsX (- ef q) (ef p) p q (Cut.cut f a b)
  cut-X {p} {q} a b = Blend.moment (Cut.s f a b) p q

  -- The crossing of a retained point with f > 0 and a generator of Gen⁻.
  base-right : ∀ {g} → G⁺ g → 0ℚ < ef g → ∀ {h} → Gen⁻ h → ∀ {c} →
    IsX (- ef h) (ef g) g h c → Hull G⁺ c
  base-right {g} Gg 0<α {h} Gh {c} X with Q.<-cmp (ef h) 0ℚ
  ... | tri< h<0 _ _ = gen (inj₂ (g , h , retained⁺ Gg 0<α , retained⁻ Gh h<0 , 0<α , h<0 ,
        IsX-unique {m = (- ef h)} {n = ef g} (pos-sum (Q.<⇒≤ (neg-pos h<0)) 0<α) X (cut-X 0<α h<0)))
  ... | tri≈ _ e _ = subst (Hull G⁺) (sym (IsX-zero-left {ef g} {g} {h} {c} 0<α (IsX-mass {(- ef h)} {0ℚ} (cong -_ e) refl X)))
        (gen (zero⁻⁺ Gh e))
  ... | tri> _ _ 0<h = ⊥-elim (Q.≤⇒≯ (gen⁻-np Gh) 0<h)

  cp-right : ∀ {g} → G⁺ g → 0ℚ < ef g → ∀ {z} → Hull Gen⁻ z → ∀ {c} →
    IsX (- ef z) (ef g) g z c → Hull G⁺ c
  cp-right Gg 0<α (gen Gh) X = base-right Gg 0<α Gh X
  cp-right {g} Gg 0<α (mix s {z1} {z2} h1 h2) {c} X =
    subst (Hull G⁺) (sym c≡) (mix s′ (cp-right Gg 0<α h1 (proj₂ E1)) (cp-right Gg 0<α h2 (proj₂ E2)))
    where
    open Split s
    β1⁺ : 0ℚ ≤ - ef z1
    β1⁺ = Q.neg-antimono-≤ (hull-np h1)
    β2⁺ : 0ℚ ≤ - ef z2
    β2⁺ = Q.neg-antimono-≤ (hull-np h2)
    E1 : ∃ λ c1 → IsX (- ef z1) (ef g) g z1 c1
    E1 = exists-X β1⁺ (Q.<⇒≤ 0<α) g z1
    E2 : ∃ λ c2 → IsX (- ef z2) (ef g) g z2 c2
    E2 = exists-X β2⁺ (Q.<⇒≤ 0<α) g z2
    s′ = split (u * ((- ef z1) + ef g)) (v * ((- ef z2) + ef g))
           (nn-mul left⁺ (nn-sum β1⁺ (Q.<⇒≤ 0<α))) (nn-mul right⁺ (nn-sum β2⁺ (Q.<⇒≤ 0<α)))
    Z : IsX (u * (- ef z1) + v * (- ef z2)) (ef g) g (Blend.mix s z1 z2) (Blend.mix s′ (proj₁ E1) (proj₁ E2))
    Z = IsX-sym {ef g} {u * (- ef z1) + v * (- ef z2)}
      (cross-mix s β1⁺ β2⁺ (Q.<⇒≤ 0<α) (IsX-sym {(- ef z1)} {ef g} (proj₂ E1)) (IsX-sym {(- ef z2)} {ef g} (proj₂ E2)))
    X′ : IsX (u * (- ef z1) + v * (- ef z2)) (ef g) g (Blend.mix s z1 z2) c
    X′ = IsX-mass {(- ef (Blend.mix s z1 z2))} (trans (cong -_ (Projection.commute s f z1 z2)) (neg-mix u v _ _)) refl X
    c≡ : c ≡ Blend.mix s′ (proj₁ E1) (proj₁ E2)
    c≡ = IsX-unique {m = u * (- ef z1) + v * (- ef z2)} {n = ef g} (pos-sum (Q.≤-trans (Q.≤-reflexive (sym (Q.+-identityˡ 0ℚ)))
           (Q.+-mono-≤ (nn-mul left⁺ β1⁺) (nn-mul right⁺ β2⁺))) 0<α) X′ Z

  cp-left : ∀ {z} → Hull Gen⁻ z → ef z < 0ℚ → ∀ {y} → Hull G⁺ y → ∀ {c} →
    IsX (- ef z) (ef y) y z c → Hull G⁺ c
  cp-left {z} hz z<0 (gen {g} Gg) {c} X with pos-or-zero (gen⁺-nn Gg)
  ... | inj₁ 0<α = cp-right Gg 0<α hz X
  ... | inj₂ e = subst (Hull G⁺) (sym (IsX-zero-right {(- ef z)} {g} {z} {c} (neg-pos z<0) (IsX-mass {m = (- ef z)} {m′ = (- ef z)} {n = ef g} {n′ = 0ℚ} refl e X))) (gen Gg)
  cp-left {z} hz z<0 (mix s {y1} {y2} h1 h2) {c} X =
    subst (Hull G⁺) (sym c≡) (mix s′ (cp-left hz z<0 h1 (proj₂ E1)) (cp-left hz z<0 h2 (proj₂ E2)))
    where
    open Split s
    m⁺ : 0ℚ ≤ - ef z
    m⁺ = Q.<⇒≤ (neg-pos z<0)
    E1 : ∃ λ c1 → IsX (- ef z) (ef y1) y1 z c1
    E1 = exists-X m⁺ (hull-nn h1) y1 z
    E2 : ∃ λ c2 → IsX (- ef z) (ef y2) y2 z c2
    E2 = exists-X m⁺ (hull-nn h2) y2 z
    s′ = split (u * (ef y1 + (- ef z))) (v * (ef y2 + (- ef z)))
           (nn-mul left⁺ (nn-sum (hull-nn h1) m⁺)) (nn-mul right⁺ (nn-sum (hull-nn h2) m⁺))
    Z : IsX (- ef z) (u * ef y1 + v * ef y2) (Blend.mix s y1 y2) z (Blend.mix s′ (proj₁ E1) (proj₁ E2))
    Z = cross-mix s (hull-nn h1) (hull-nn h2) m⁺ (proj₂ E1) (proj₂ E2)
    X′ : IsX (- ef z) (u * ef y1 + v * ef y2) (Blend.mix s y1 y2) z c
    X′ = IsX-mass {m = (- ef z)} {m′ = (- ef z)} {n = ef (Blend.mix s y1 y2)} {n′ = u * ef y1 + v * ef y2} refl (Projection.commute s f y1 y2) X
    c≡ : c ≡ Blend.mix s′ (proj₁ E1) (proj₁ E2)
    c≡ = IsX-unique {m = (- ef z)} {n = u * ef y1 + v * ef y2} (Q.<-≤-trans (neg-pos z<0) (Q.≤-trans (Q.≤-reflexive (sym (Q.+-identityʳ _)))
           (Q.+-monoʳ-≤ (- ef z) (Q.≤-trans (Q.≤-reflexive (sym (Q.+-identityˡ 0ℚ)))
             (Q.+-mono-≤ (nn-mul left⁺ (hull-nn h1)) (nn-mul right⁺ (hull-nn h2))))))) X′ Z
