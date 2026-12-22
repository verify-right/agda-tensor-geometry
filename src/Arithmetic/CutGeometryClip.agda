{-# OPTIONS --safe --without-K #-}
-- The easy half of the clipped-hull identity, and the seam lemma.
--
-- For a finite list V of points of ℚ² and the cut form f, let
--   Gen⁺ = {v ∈ V | f v ≥ 0} ∪ {cut f (u, v) | u, v ∈ V, f u > 0 > f v}.
-- `gen⁺-upper` proves  Hull Gen⁺ ⊆ Upper f (Hull V)  (the inclusion ⊇ of
--   Upper f (Hull V) = Hull Gen⁺ ),
-- because every generator lies in Hull V with f ≥ 0 and Upper f (Hull V)
-- is convex. The reverse inclusion is not proved here.
--
-- `seam-hull` is the lemma behind it: if f ≥ 0 on a set G of generators,
-- every point of Hull G with f = 0 lies in the hull of the generators of G
-- with f = 0. (A convex combination with f = 0 puts no weight on a
-- generator with f > 0.)
module Arithmetic.CutGeometryClip where

open import Arithmetic.ConvexSplit using (Point; Split; module Blend)
open import Arithmetic.ProjectionBlend using (AffineForm; module Projection)
open import Arithmetic.CutGeometry
open import Arithmetic.CutGeometryDual using (hull-lo)
open import Arithmetic.CutGeometryHull using (upper-convex)
open import Arithmetic.CutIntersection using (module Cut)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.List.Base using (List)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.Product.Base using (_×_; _,_; ∃)
open import Data.Rational.Base using (ℚ; 0ℚ; 1ℚ; _+_; _*_; _≤_; _<_)
import Data.Rational.Properties as Q
open import Data.Rational.Tactic.RingSolver using (solve-∀)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Relation.Binary.Definitions using (Tri; tri<; tri≈; tri>)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong; cong₂; trans; sym; subst)

module _ (f : AffineForm) (V′ : List Point) where
  private ef = AffineForm.eval f

  -- The crossing of [u, v] with the line f = 0.
  Cross : Point → Set
  Cross x = ∃ λ u → ∃ λ v → u ∈ V′ × v ∈ V′ ×
    ∃ λ (p : 0ℚ < ef u) → ∃ λ (q : ef v < 0ℚ) → x ≡ Cut.cut f p q

  -- Generators of the upper piece: retained points and crossings.
  Gen⁺ : Point → Set
  Gen⁺ x = (x ∈ V′ × 0ℚ ≤ ef x) ⊎ Cross x

  gen⁺-upper : ∀ {x} → Hull Gen⁺ x → Upper f (Hull (_∈ V′)) x
  gen⁺-upper (gen (inj₁ (m , p))) = gen m , p
  gen⁺-upper (gen (inj₂ (u , v , mu , mv , p , q , refl))) =
    mix (Cut.s f p q) (gen mu) (gen mv) , Q.≤-reflexive (sym (Cut.on-line f p q))
  gen⁺-upper (mix s hp hq) = upper-convex f hull-convex s (gen⁺-upper hp) (gen⁺-upper hq)

------------------------------------------------------------------------
-- Seam lemma

module _ (f : AffineForm) {G : Point → Set} (nn : ∀ {g} → G g → 0ℚ ≤ AffineForm.eval f g) where
  private
    ef = AffineForm.eval f
    Z : Point → Set
    Z y = G y × ef y ≡ 0ℚ

    sum-zero : ∀ {a b} → 0ℚ ≤ a → 0ℚ ≤ b → a + b ≡ 0ℚ → a ≡ 0ℚ
    sum-zero {a} {b} 0≤a 0≤b e = Q.≤-antisym
      (Q.≤-trans (Q.≤-trans (Q.≤-reflexive (sym (Q.+-identityʳ a))) (Q.+-monoʳ-≤ a 0≤b))
        (Q.≤-reflexive e))
      0≤a

    zero-of-pos : ∀ {u a} → 0ℚ < u → 0ℚ ≤ a → u * a ≡ 0ℚ → a ≡ 0ℚ
    zero-of-pos {u} {a} 0<u 0≤a h = Q.≤-antisym
      (Q.*-cancelˡ-≤-pos u {{Data.Rational.Base.positive 0<u}}
        (Q.≤-trans (Q.≤-reflexive h) (Q.≤-reflexive (sym (Q.*-zeroʳ u)))))
      0≤a

    nn-mul′ : ∀ {a b} → 0ℚ ≤ a → 0ℚ ≤ b → 0ℚ ≤ a * b
    nn-mul′ {a} {b} 0≤a 0≤b = Q.≤-trans (Q.≤-reflexive (sym (Q.*-zeroʳ a)))
      (Q.*-monoˡ-≤-nonNeg a {{Data.Rational.Base.nonNegative 0≤a}} 0≤b)

    swap-sum : ∀ a b → a + b ≡ b + a
    swap-sum = solve-∀

  seam-mix : ∀ {a b} (s : Split a b) {p q} → Hull G p → Hull G q →
    (ef p ≡ 0ℚ → Hull Z p) → (ef q ≡ 0ℚ → Hull Z q) →
    ef (Blend.mix s p q) ≡ 0ℚ → Hull Z (Blend.mix s p q)
  seam-mix s {p} {q} hp hq Ip Iq e = cases (Q.<-cmp 0ℚ u) (Q.<-cmp 0ℚ v)
    where
    open Split s
    np = hull-lo f nn hp
    nq = hull-lo f nn hq
    e′ : u * ef p + v * ef q ≡ 0ℚ
    e′ = trans (sym (Projection.commute s f p q)) e
    up : u * ef p ≡ 0ℚ
    up = sum-zero (nn-mul′ left⁺ np) (nn-mul′ right⁺ nq) e′
    vq : v * ef q ≡ 0ℚ
    vq = sum-zero (nn-mul′ right⁺ nq) (nn-mul′ left⁺ np) (trans (swap-sum (v * ef q) (u * ef p)) e′)

    -- A weight 1 on one point makes the blend that point.
    mix-right : u ≡ 0ℚ → v ≡ 1ℚ → Blend.mix s p q ≡ q
    mix-right u0 v1 = cong₂ _,_ (alg u0 v1 _ _) (alg u0 v1 _ _)
      where
      alg : ∀ {u v} → u ≡ 0ℚ → v ≡ 1ℚ → ∀ x y → u * x + v * y ≡ y
      alg refl refl x y = lemma x y
        where lemma : ∀ x y → 0ℚ * x + 1ℚ * y ≡ y
              lemma = solve-∀
    mix-left : v ≡ 0ℚ → u ≡ 1ℚ → Blend.mix s p q ≡ p
    mix-left v0 u1 = cong₂ _,_ (alg v0 u1 _ _) (alg v0 u1 _ _)
      where
      alg : ∀ {u v} → v ≡ 0ℚ → u ≡ 1ℚ → ∀ x y → u * x + v * y ≡ x
      alg refl refl x y = lemma x y
        where lemma : ∀ x y → 1ℚ * x + 0ℚ * y ≡ x
              lemma = solve-∀

    u≡1 : v ≡ 0ℚ → u ≡ 1ℚ
    u≡1 v0 = trans (sym (Q.+-identityʳ u)) (trans (cong (u +_) (sym v0)) unit)
    v≡1 : u ≡ 0ℚ → v ≡ 1ℚ
    v≡1 u0 = trans (sym (Q.+-identityˡ v)) (trans (cong (_+ v) (sym u0)) unit)
    0≢1 : 0ℚ ≡ 1ℚ → ⊥
    0≢1 ()

    cases : Tri (0ℚ < u) (0ℚ ≡ u) (u < 0ℚ) → Tri (0ℚ < v) (0ℚ ≡ v) (v < 0ℚ) →
      Hull Z (Blend.mix s p q)
    cases (tri< 0<u _ _) (tri< 0<v _ _) =
      mix s (Ip (zero-of-pos 0<u np up)) (Iq (zero-of-pos 0<v nq vq))
    cases (tri< 0<u _ _) (tri≈ _ 0≡v _) =
      subst (Hull Z) (sym (mix-left (sym 0≡v) (u≡1 (sym 0≡v)))) (Ip (zero-of-pos 0<u np up))
    cases (tri≈ _ 0≡u _) (tri< 0<v _ _) =
      subst (Hull Z) (sym (mix-right (sym 0≡u) (v≡1 (sym 0≡u)))) (Iq (zero-of-pos 0<v nq vq))
    cases (tri≈ _ 0≡u _) (tri≈ _ 0≡v _) = ⊥-elim (0≢1
      (trans (sym (Q.+-identityˡ 0ℚ)) (trans (cong₂ _+_ 0≡u 0≡v) unit)))
    cases (tri> _ _ u<0) _ = ⊥-elim (Q.≤⇒≯ left⁺ u<0)
    cases _ (tri> _ _ v<0) = ⊥-elim (Q.≤⇒≯ right⁺ v<0)

  seam-hull : ∀ {x} → Hull G x → ef x ≡ 0ℚ → Hull Z x
  seam-hull (gen g) e = gen (g , e)
  seam-hull (mix s hp hq) e = seam-mix s hp hq (seam-hull hp) (seam-hull hq) e
