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
open import Arithmetic.ProjectionBlend using (AffineForm; affine; module Projection)
open import Arithmetic.CutGeometry
open import Arithmetic.CutGeometryAuto using (neg; eval-neg; Lower⇔Upper)
open import Arithmetic.CutGeometryClip
open import Arithmetic.CutGeometryCross
open import Arithmetic.CutGeometryDecomp
open import Arithmetic.CutGeometryDual using (hull-lo; hull-hi)
open import Arithmetic.CutGeometryHull using (lower-convex)
open import Arithmetic.CutIntersection using (module Cut)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.List.Base using (List)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.Product.Base using (_×_; _,_; ∃; proj₁; proj₂)
open import Data.Rational.Base using (ℚ; 0ℚ; 1ℚ; _+_; _-_; _*_; -_; _≤_; _<_)
import Data.Rational.Properties as Q
open import Data.Rational.Tactic.RingSolver using (solve-∀)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Relation.Binary.Definitions using (Tri; tri<; tri≈; tri>)
open import Relation.Nullary.Decidable using (toWitness)
open import Data.Unit.Base using (tt)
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

------------------------------------------------------------------------
-- The clipped hull

hull-map : ∀ {V W : Point → Set} → (∀ {g} → V g → W g) → ∀ {x} → Hull V x → Hull W x
hull-map φ (gen v) = gen (φ v)
hull-map φ (mix s hp hq) = mix s (hull-map φ hp) (hull-map φ hq)

private
  cancel : ∀ {t a b} → 0ℚ < t → t * a ≡ t * b → a ≡ b
  cancel {t} {a} {b} 0<t h = Q.≤-antisym
    (Q.*-cancelˡ-≤-pos t {{Data.Rational.Base.positive 0<t}} (Q.≤-reflexive h))
    (Q.*-cancelˡ-≤-pos t {{Data.Rational.Base.positive 0<t}} (Q.≤-reflexive (sym h)))

  -- Evaluation of an affine form on a blend with total weight 1.
  ef-blend : ∀ (f : AffineForm) P N y z → P + N ≡ 1ℚ →
    AffineForm.eval f (add (scale P y) (scale N z)) ≡ P * AffineForm.eval f y + N * AffineForm.eval f z
  ef-blend (affine cx cy c0) P N (y1 , y2) (z1 , z2) h =
    trans (alg cx cy c0 P N y1 y2 z1 z2)
      (trans (cong (λ t → (P * (cx * y1 + cy * y2 + c0) + N * (cx * z1 + cy * z2 + c0)) + (1ℚ - t) * c0) h)
        (trans (cong (λ t → (P * (cx * y1 + cy * y2 + c0) + N * (cx * z1 + cy * z2 + c0)) + t * c0) (Q.+-inverseʳ 1ℚ))
          (trans (cong (λ t → (P * (cx * y1 + cy * y2 + c0) + N * (cx * z1 + cy * z2 + c0)) + t) (Q.*-zeroˡ c0))
            (Q.+-identityʳ _))))
    where
    alg : ∀ cx cy c0 P N y1 y2 z1 z2 →
      cx * (P * y1 + N * z1) + cy * (P * y2 + N * z2) + c0 ≡
      (P * (cx * y1 + cy * y2 + c0) + N * (cx * z1 + cy * z2 + c0)) + (1ℚ - (P + N)) * c0
    alg = solve-∀

private
  clip-scalar : ∀ α β P N a x y z c → x ≡ P * y + N * z → (β + α) * c ≡ β * y + α * z →
    a ≡ P * α + N * (- β) → α * x ≡ a * y + (N * (α + β)) * c
  clip-scalar α β P N a x y z c hx hc ha =
    trans (cong (α *_) hx) (trans (reg α β P N y z)
      (trans (cong₂ _+_ (cong (_* y) (sym ha)) (cong (N *_) (sym hc)))
        (cong (a * y +_) (by2 N α β c))))
    where
    by2 : ∀ N α β c → N * ((β + α) * c) ≡ (N * (α + β)) * c
    by2 = solve-∀
    reg : ∀ α β P N y z → α * (P * y + N * z) ≡ (P * α + N * (- β)) * y + N * (β * y + α * z)
    reg = solve-∀

  ab-sum : ∀ α β P N a → P + N ≡ 1ℚ → a ≡ P * α + N * (- β) → a + N * (α + β) ≡ α
  ab-sum α β P N a unit ha = trans (cong (_+ N * (α + β)) ha)
    (trans (alg α β P N) (trans (cong (_* α) unit) (Q.*-identityˡ α)))
    where alg : ∀ α β P N → (P * α + N * (- β)) + N * (α + β) ≡ (P + N) * α
          alg = solve-∀

  blend-one : ∀ P N (y z : Point) → P ≡ 1ℚ → N ≡ 0ℚ → add (scale P y) (scale N z) ≡ y
  blend-one P N (y1 , y2) (z1 , z2) refl refl = pt≡ (alg y1 z1) (alg y2 z2)
    where alg : ∀ a b → 1ℚ * a + 0ℚ * b ≡ a
          alg = solve-∀

  blend-zero : ∀ P N (y z : Point) → P ≡ 0ℚ → N ≡ 1ℚ → add (scale P y) (scale N z) ≡ z
  blend-zero P N (y1 , y2) (z1 , z2) refl refl = pt≡ (alg y1 z1) (alg y2 z2)
    where alg : ∀ a b → 0ℚ * a + 1ℚ * b ≡ b
          alg = solve-∀

  -- A split of weights summing to 1 is the blend.
  blend-unit : ∀ {P N} (h1 : 0ℚ ≤ P) (h2 : 0ℚ ≤ N) (y z : Point) → P + N ≡ 1ℚ →
    Blend.mix (split P N h1 h2) y z ≡ add (scale P y) (scale N z)
  blend-unit {P} {N} h1 h2 (y1 , y2) (z1 , z2) unit = pt≡ (coord (cong proj₁ mom)) (coord (cong proj₂ mom))
    where
    mom = Blend.moment (split P N h1 h2) (y1 , y2) (z1 , z2)
    coord : ∀ {r a b} → (P + N) * r ≡ P * a + N * b → r ≡ P * a + N * b
    coord {r} e = trans (sym (Q.*-identityˡ r)) (trans (cong (_* r) (sym unit)) e)

  neg-neg : ∀ w → - (- w) ≡ w
  neg-neg = solve-∀

  neg-term : ∀ P N w → 0ℚ ≤ P → 0ℚ < N → w < 0ℚ → P * 0ℚ + N * w < 0ℚ
  neg-term P N w 0≤P 0<N w<0 = subst (_< 0ℚ) (sym e)
    (Q.<-≤-trans (Q.*-monoʳ-<-pos N {{Data.Rational.Base.positive 0<N}} w<0) (Q.≤-reflexive (Q.*-zeroʳ N)))
    where e : P * 0ℚ + N * w ≡ N * w
          e = trans (cong (_+ N * w) (Q.*-zeroʳ P)) (Q.+-identityˡ (N * w))

module _ (f : AffineForm) (V′ : List Point) where
  private
    ef = AffineForm.eval f
    G⁺ = Gen⁺ f V′

  -- Points of Hull Gen⁻ on the line f = 0 are in Hull Gen⁺.
  seam⁻⁺ : ∀ {z} → Hull (Gen⁻ f V′) z → ef z ≡ 0ℚ → Hull G⁺ z
  seam⁻⁺ {z} hz e = hull-map (λ { (Gg , e′) → zero⁻⁺ f V′ Gg (trans (sym (neg-neg (ef _))) (cong -_ (trans (sym (eval-neg f _)) e′))) })
    (seam-hull (neg f) nn hz (trans (eval-neg f z) (cong -_ e)))
    where
    nn : ∀ {g} → Gen⁻ f V′ g → 0ℚ ≤ AffineForm.eval (neg f) g
    nn {g} Gg = Q.≤-trans (Q.neg-antimono-≤ (gen⁻-np f V′ Gg)) (Q.≤-reflexive (sym (eval-neg f g)))

  clip-decomp : ∀ {x} → Decomp (Hull G⁺) (Hull (Gen⁻ f V′)) x → 0ℚ ≤ ef x → Hull G⁺ x
  clip-decomp {x} D 0≤fx = case-N (pos-or-zero D.N⁺)
    where
    module D = Decomp D
    case-N : (0ℚ < D.N) ⊎ (D.N ≡ 0ℚ) → Hull G⁺ x
    case-N (inj₂ N0) = subst (Hull G⁺) (sym (trans D.blend (blend-one D.P D.N D.y D.z P1 N0)))
      (D.inA (subst (0ℚ <_) (sym P1) (toWitness {a? = 0ℚ Q.<? 1ℚ} tt)))
      where P1 : D.P ≡ 1ℚ
            P1 = trans (sym (Q.+-identityʳ D.P)) (trans (cong (D.P +_) (sym N0)) D.unit)
    case-N (inj₁ 0<N) = case-P (pos-or-zero D.P⁺)
      where
      hz : Hull (Gen⁻ f V′) D.z
      hz = D.inB 0<N
      case-P : (0ℚ < D.P) ⊎ (D.P ≡ 0ℚ) → Hull G⁺ x
      case-P (inj₂ P0) = subst (Hull G⁺) (sym x≡z) (seam⁻⁺ hz (Q.≤-antisym (hull-np f V′ hz)
          (subst (λ w → 0ℚ ≤ ef w) x≡z 0≤fx)))
        where
        N1 : D.N ≡ 1ℚ
        N1 = trans (sym (Q.+-identityˡ D.N)) (trans (cong (_+ D.N) (sym P0)) D.unit)
        x≡z : x ≡ D.z
        x≡z = trans D.blend (blend-zero D.P D.N D.y D.z P0 N1)
      case-P (inj₁ 0<P) = case-F (Q.<-cmp (ef D.z) 0ℚ)
        where
        hy : Hull G⁺ D.y
        hy = D.inA 0<P
        fx : ef x ≡ D.P * ef D.y + D.N * ef D.z
        fx = trans (cong ef D.blend) (ef-blend f D.P D.N D.y D.z D.unit)
        case-F : Tri (ef D.z < 0ℚ) (ef D.z ≡ 0ℚ) (0ℚ < ef D.z) → Hull G⁺ x
        case-F (tri≈ _ e _) = subst (Hull G⁺) (sym (trans D.blend (sym (blend-unit D.P⁺ D.N⁺ D.y D.z D.unit))))
          (mix (split D.P D.N D.P⁺ D.N⁺) hy (seam⁻⁺ hz e))
        case-F (tri> _ _ 0<z) = ⊥-elim (Q.≤⇒≯ (hull-np f V′ hz) 0<z)
        case-F (tri< z<0 _ _) = main
          where
          α = ef D.y
          β = - ef D.z
          α⁺ : 0ℚ ≤ α
          α⁺ = hull-nn f V′ hy
          β>0 : 0ℚ < β
          β>0 = neg-pos z<0
          X : ∃ λ c → IsX β α D.y D.z c
          X = exists-X (Q.<⇒≤ β>0) α⁺ D.y D.z
          c = proj₁ X
          hc : Hull G⁺ c
          hc = cp-left f V′ hz z<0 hy (proj₂ X)
          -- α > 0, otherwise f x < 0.
          α>0 : 0ℚ < α
          α>0 = case-α (pos-or-zero α⁺)
            where
            case-α : (0ℚ < α) ⊎ (α ≡ 0ℚ) → 0ℚ < α
            case-α (inj₁ p) = p
            case-α (inj₂ α0) = ⊥-elim (Q.≤⇒≯ 0≤fx neg-fx)
              where
              neg-fx : ef x < 0ℚ
              neg-fx = subst (_< 0ℚ) (sym (trans fx (cong (λ t → D.P * t + D.N * ef D.z) α0)))
                (neg-term D.P D.N (ef D.z) D.P⁺ 0<N z<0)
          b⁺ : 0ℚ ≤ D.N * (α + β)
          b⁺ = nn-mul D.N⁺ (nn-sum α⁺ (Q.<⇒≤ β>0))
          s2 = split (ef x) (D.N * (α + β)) 0≤fx b⁺
          ha : ef x ≡ D.P * α + D.N * (- β)
          ha = trans fx (cong (λ t → D.P * α + D.N * t) (sym (neg-neg (ef D.z))))
          sum≡ : ef x + D.N * (α + β) ≡ α
          sum≡ = ab-sum α β D.P D.N (ef x) D.unit ha
          mom = Blend.moment s2 D.y c
          co : ∀ {r xv yv zv cv} → (ef x + D.N * (α + β)) * r ≡ ef x * yv + (D.N * (α + β)) * cv →
            xv ≡ D.P * yv + D.N * zv → (β + α) * cv ≡ β * yv + α * zv → α * r ≡ α * xv
          co {r} {xv} {yv} {zv} {cv} m hx hcv = trans (cong (_* r) (sym sum≡)) (trans m
            (sym (clip-scalar α β D.P D.N (ef x) xv yv zv cv hx hcv ha)))
          main : Hull G⁺ x
          main = subst (Hull G⁺) mix≡x (mix s2 hy hc)
            where
            mix≡x : Blend.mix s2 D.y c ≡ x
            mix≡x = pt≡ (cancel α>0 (co (cong proj₁ mom) (cong proj₁ D.blend) (cong proj₁ (proj₂ X))))
                        (cancel α>0 (co (cong proj₂ mom) (cong proj₂ D.blend) (cong proj₂ (proj₂ X))))

  -- Upper f (Hull V) ⊆ Hull Gen⁺.
  clip : ∀ {x} → Upper f (Hull (_∈ V′)) x → Hull G⁺ x
  clip (hx , 0≤fx) = clip-decomp (hull-split (hull-map side hx)) 0≤fx
    where
    side : ∀ {v} → v ∈ V′ → G⁺ v ⊎ Gen⁻ f V′ v
    side {v} m = by (Q.≤-total 0ℚ (ef v))
      where by : (0ℚ ≤ ef v) ⊎ (ef v ≤ 0ℚ) → G⁺ v ⊎ Gen⁻ f V′ v
            by (inj₁ p) = inj₁ (inj₁ (m , p))
            by (inj₂ p) = inj₂ (inj₁ (m , p))

  -- Upper f (Hull V) = Hull Gen⁺.
  upper-hull : ∀ {x} → (Upper f (Hull (_∈ V′)) x → Hull G⁺ x) × (Hull G⁺ x → Upper f (Hull (_∈ V′)) x)
  upper-hull = clip , gen⁺-upper f V′

  -- Hull Gen⁻ ⊆ Lower f (Hull V).
  gen⁻-lower : ∀ {x} → Hull (Gen⁻ f V′) x → Lower f (Hull (_∈ V′)) x
  gen⁻-lower (gen (inj₁ (m , p))) = gen m , p
  gen⁻-lower (gen (inj₂ (u , v , mu , mv , p , q , refl))) =
    mix (Cut.s f p q) (gen mu) (gen mv) , Q.≤-reflexive (Cut.on-line f p q)
  gen⁻-lower (mix s hp hq) = lower-convex f hull-convex s (gen⁻-lower hp) (gen⁻-lower hq)

  -- The generators for the cut form −f are generators for Gen⁻.
  neg-gen : ∀ {g} → Gen⁺ (neg f) V′ g → Gen⁻ f V′ g
  neg-gen {g} (inj₁ (m , p)) = inj₁ (m , Q.≤-trans (Q.≤-reflexive (sym (neg-neg (ef g))))
    (Q.≤-trans (Q.neg-antimono-≤ (Q.≤-trans p (Q.≤-reflexive (eval-neg f g)))) Q.≤-refl))
  neg-gen (inj₂ (u , v , mu , mv , p , q , refl)) = inj₂ (v , u , mv , mu , p′ , q′ , eq)
    where
    q′ : ef u < 0ℚ
    q′ = subst (_< 0ℚ) (neg-neg (ef u)) (Q.neg-antimono-< (subst (0ℚ <_) (eval-neg f u) p))
    p′ : 0ℚ < ef v
    p′ = subst (0ℚ <_) (neg-neg (ef v)) (Q.neg-antimono-< (subst (_< 0ℚ) (eval-neg f v) q))
    X1 : IsX (AffineForm.eval (neg f) u) (- AffineForm.eval (neg f) v) v u (Cut.cut (neg f) {u} {v} p q)
    X1 = IsX-sym {(- AffineForm.eval (neg f) v)} {AffineForm.eval (neg f) u} (cut-X (neg f) V′ {u} {v} p q)
    eq : Cut.cut (neg f) {u} {v} p q ≡ Cut.cut f {v} {u} p′ q′
    eq = IsX-unique {m = (- ef u)} {n = ef v} (pos-sum (Q.<⇒≤ (neg-pos q′)) p′)
      (IsX-mass (eval-neg f u) (trans (cong -_ (eval-neg f v)) (neg-neg (ef v))) X1)
      (cut-X f V′ {v} {u} p′ q′)

module _ (f : AffineForm) (V′ : List Point) where
  -- Lower f (Hull V) ⊆ Hull Gen⁻, by the cut form −f.
  clip⁻ : ∀ {x} → Lower f (Hull (_∈ V′)) x → Hull (Gen⁻ f V′) x
  clip⁻ Lx = hull-map (neg-gen f V′) (clip (neg f) V′ (proj₁ (Lower⇔Upper f (Hull (_∈ V′))) Lx))

  -- Lower f (Hull V) = Hull Gen⁻.
  lower-hull : ∀ {x} → (Lower f (Hull (_∈ V′)) x → Hull (Gen⁻ f V′) x) × (Hull (Gen⁻ f V′) x → Lower f (Hull (_∈ V′)) x)
  lower-hull = clip⁻ , gen⁻-lower f V′
