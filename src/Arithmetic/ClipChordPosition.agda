{-# OPTIONS --safe --without-K #-}
-- Position of the chord of a clipped walk in the angular order.
--
-- Let X cut the closed walk D ++ U by ⟨u,·⟩ ≥ c (Arithmetic.ClipDecomp) and let
-- ch = Σ run be the chord from x₁ to x₂ (Arithmetic.ClipHull.chord). Put
-- v = (u₂, −u₁) and h = ⟨v,ch⟩ = along u ch.
--
-- Theorem `chord-perp`. ⟨u,ch⟩ = 0, since x₁ and x₂ lie on the cut line.
--
-- Theorem `cross-identity`. If ⟨u,ch⟩ = 0, then for all x
--
--     ⟨u,u⟩ · cross x ch = −h · ⟨u,x⟩ ,     ⟨u,u⟩ · cross ch x = h · ⟨u,x⟩ .
--
-- Theorem `chord-position`. If h ≥ 0, then cross x ch ≥ 0 whenever ⟨u,x⟩ ≤ 0
-- and cross ch y ≥ 0 whenever ⟨u,y⟩ ≥ 0. So the chord follows every falling
-- edge and precedes every rising edge in the weak angular order `Sorted`
-- (Arithmetic.ProjectionChain): it sits at the turning point between D and U,
-- not merely between ed and ed′.
--
-- The remaining hypothesis h ≥ 0 says that x₂ lies on the side of x₁ towards
-- which the kept polygon lies along the cut line. It is the convexity of P:
-- every vertex of P is to the left of the exit edge ed, that is
-- cross ed (x − q) ≥ 0, which gives h · ⟨u,ed⟩ ≤ 0 with ⟨u,ed⟩ < 0. It is not
-- proved here: it needs that the blocks D and U are angle-sorted, which
-- Arithmetic.ClipRotate.Rotation does not record.
module Arithmetic.ClipChordPosition where

open import Arithmetic.ClipDecomp using (Cut)
open import Arithmetic.ClipExit using (dot-add)
open import Arithmetic.ClipHull using (x₁; x₂; chord)
open import Arithmetic.ClipPerimeter using (run)
open import Arithmetic.ClipWalk using (start∈)
open import Arithmetic.ConvexSplit using (Point; add; scale)
open import Arithmetic.PolygonPerimeter using (sumV)
open import Arithmetic.ProjectionChain using (Vec; dot; cross; vertices)
open import Data.List.Base using (_++_)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Data.Rational.Base using (ℚ; 0ℚ; _+_; _-_; _*_; -_; _≤_; _<_; nonNegative; nonPositive; positive; negative)
open import Relation.Nullary.Decidable using (yes; no)
import Data.Rational.Properties as Q
open import Data.Rational.Tactic.RingSolver using (solve-∀)
open import Relation.Binary.Definitions using (tri<; tri≈; tri>)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst)

-- The component of c along the cut line, in the direction (u₂, −u₁).
along : Vec → Vec → ℚ
along (u₁ , u₂) (c₁ , c₂) = u₂ * c₁ - u₁ * c₂

private
  -- ⟨u,u⟩ · cross x c + h · ⟨u,x⟩ = (u₂x₁ − u₁x₂) · ⟨u,c⟩.
  ident : ∀ u₁ u₂ x₁ x₂ c₁ c₂ →
    (u₁ * u₁ + u₂ * u₂) * (x₁ * c₂ - x₂ * c₁) + (u₂ * c₁ - u₁ * c₂) * (u₁ * x₁ + u₂ * x₂)
      ≡ (u₂ * x₁ - u₁ * x₂) * (u₁ * c₁ + u₂ * c₂)
  ident = solve-∀

  ident′ : ∀ u₁ u₂ y₁ y₂ c₁ c₂ →
    (u₁ * u₁ + u₂ * u₂) * (c₁ * y₂ - c₂ * y₁)
      ≡ (u₂ * c₁ - u₁ * c₂) * (u₁ * y₁ + u₂ * y₂) - (u₂ * y₁ - u₁ * y₂) * (u₁ * c₁ + u₂ * c₂)
  ident′ = solve-∀

  from-sum : ∀ a b → a + b ≡ 0ℚ → a ≡ - b
  from-sum a b h = trans (lem a b) (trans (cong (_+ (- b)) h) (Q.+-identityˡ (- b)))
    where
    lem : ∀ a b → a ≡ (a + b) + (- b)
    lem = solve-∀

  sub-zero : ∀ a → a - 0ℚ ≡ a
  sub-zero = solve-∀

  cancel-left : ∀ a b → b ≡ (a + b) - a
  cancel-left = solve-∀

  nn* : ∀ {a b} → 0ℚ ≤ a → 0ℚ ≤ b → 0ℚ ≤ a * b
  nn* {a} {b} ha hb = Q.nonNegative⁻¹ (a * b) {{Q.nonNeg*nonNeg⇒nonNeg a {{nonNegative ha}} b {{nonNegative hb}}}}

  np* : ∀ {a b} → 0ℚ ≤ a → b ≤ 0ℚ → a * b ≤ 0ℚ
  np* {a} {b} ha hb = Q.nonPositive⁻¹ (a * b) {{Q.nonNeg*nonPos⇒nonPos a {{nonNegative ha}} b {{nonPositive hb}}}}

  -- Dividing a nonnegative product by a positive factor.
  pos-div : ∀ {a b} → 0ℚ < a → 0ℚ ≤ a * b → 0ℚ ≤ b
  pos-div {a} {b} 0<a h with Q.<-cmp b 0ℚ
  ... | tri< b<0 _ _ = ⊥-elim (Q.≤⇒≯ h
        (Q.negative⁻¹ (a * b) {{Q.pos*neg⇒neg a {{positive 0<a}} b {{negative b<0}}}}))
  ... | tri≈ _ eq _ = Q.≤-reflexive (sym eq)
  ... | tri> _ _ gt = Q.<⇒≤ gt

  sq-nonneg : ∀ a → 0ℚ ≤ a * a
  sq-nonneg a with Q.<-cmp a 0ℚ
  ... | tri< a<0 _ _ = Q.<⇒≤ (Q.positive⁻¹ (a * a) {{Q.neg*neg⇒pos a {{negative a<0}} a {{negative a<0}}}})
  ... | tri≈ _ eq _ = Q.≤-reflexive (sym (trans (cong (_* a) eq) (Q.*-zeroˡ a)))
  ... | tri> _ _ 0<a = Q.<⇒≤ (Q.positive⁻¹ (a * a) {{Q.pos*pos⇒pos a {{positive 0<a}} a {{positive 0<a}}}})

  sq-pos : ∀ a → (a ≡ 0ℚ → ⊥) → 0ℚ < a * a
  sq-pos a n with Q.<-cmp a 0ℚ
  ... | tri< a<0 _ _ = Q.positive⁻¹ (a * a) {{Q.neg*neg⇒pos a {{negative a<0}} a {{negative a<0}}}}
  ... | tri≈ _ eq _ = ⊥-elim (n eq)
  ... | tri> _ _ 0<a = Q.positive⁻¹ (a * a) {{Q.pos*pos⇒pos a {{positive 0<a}} a {{positive 0<a}}}}

  dot-zero : ∀ u₁ u₂ x₁ x₂ → u₁ ≡ 0ℚ → u₂ ≡ 0ℚ → dot (u₁ , u₂) (x₁ , x₂) ≡ 0ℚ
  dot-zero u₁ u₂ x₁ x₂ refl refl = trans (cong₂ _+_ (Q.*-zeroˡ x₁) (Q.*-zeroˡ x₂)) (Q.+-identityˡ 0ℚ)

-- ⟨u,u⟩ > 0 as soon as ⟨u,·⟩ separates two points.
norm-pos : ∀ u a b → dot u b < dot u a → 0ℚ < dot u u
norm-pos (u₁ , u₂) a@(a₁ , a₂) b@(b₁ , b₂) lt with u₁ Q.≟ 0ℚ | u₂ Q.≟ 0ℚ
... | no n₁ | _ = subst (_< u₁ * u₁ + u₂ * u₂) (Q.+-identityˡ 0ℚ) (Q.+-mono-<-≤ (sq-pos u₁ n₁) (sq-nonneg u₂))
... | yes _ | no n₂ = subst (_< u₁ * u₁ + u₂ * u₂) (Q.+-identityˡ 0ℚ) (Q.+-mono-≤-< (sq-nonneg u₁) (sq-pos u₂ n₂))
... | yes z₁ | yes z₂ = ⊥-elim (Q.<-irrefl refl
  (subst₂′ (dot-zero u₁ u₂ b₁ b₂ z₁ z₂) (dot-zero u₁ u₂ a₁ a₂ z₁ z₂) lt))
  where
  subst₂′ : ∀ {x y x′ y′ : ℚ} → x ≡ x′ → y ≡ y′ → x < y → x′ < y′
  subst₂′ refl refl h = h

-- Theorem. For ⟨u,c⟩ = 0, the cross products of c with x are ⟨u,x⟩ times the
-- component of c along the cut line, up to the factor ⟨u,u⟩.
cross-identity : ∀ u x c → dot u c ≡ 0ℚ →
  (dot u u * cross x c ≡ - (along u c * dot u x)) × (dot u u * cross c x ≡ along u c * dot u x)
cross-identity (u₁ , u₂) (x₁ , x₂) (c₁ , c₂) perp = left , right
  where
  n = u₁ * u₁ + u₂ * u₂
  h = u₂ * c₁ - u₁ * c₂
  g = u₁ * x₁ + u₂ * x₂
  left : n * (x₁ * c₂ - x₂ * c₁) ≡ - (h * g)
  left = from-sum (n * (x₁ * c₂ - x₂ * c₁)) (h * g)
    (trans (ident u₁ u₂ x₁ x₂ c₁ c₂) (trans (cong ((u₂ * x₁ - u₁ * x₂) *_) perp) (Q.*-zeroʳ (u₂ * x₁ - u₁ * x₂))))
  right : n * (c₁ * x₂ - c₂ * x₁) ≡ h * g
  right = trans (ident′ u₁ u₂ x₁ x₂ c₁ c₂)
    (trans (cong (λ z → h * g - (u₂ * x₁ - u₁ * x₂) * z) perp)
      (trans (cong (λ z → h * g - z) (Q.*-zeroʳ (u₂ * x₁ - u₁ * x₂))) (sub-zero (h * g))))

-- Theorem. A chord ⟂ u that points along (u₂,−u₁) follows the falling vectors
-- and precedes the rising vectors in the weak angular order.
chord-position : ∀ {u c} → 0ℚ < dot u u → dot u c ≡ 0ℚ → 0ℚ ≤ along u c →
  (∀ x → dot u x ≤ 0ℚ → 0ℚ ≤ cross x c) × (∀ y → 0ℚ ≤ dot u y → 0ℚ ≤ cross c y)
chord-position {u} {c} n perp h = fall , rise
  where
  fall : ∀ x → dot u x ≤ 0ℚ → 0ℚ ≤ cross x c
  fall x g = pos-div n (subst (0ℚ ≤_) (sym (proj₁ (cross-identity u x c perp))) (Q.neg-antimono-≤ (np* h g)))
  rise : ∀ y → 0ℚ ≤ dot u y → 0ℚ ≤ cross c y
  rise y g = pos-div n (subst (0ℚ ≤_) (sym (proj₂ (cross-identity u y c perp))) (nn* h g))

-- The chord of a cut lies on the cut line.
module _ {u c p₀ D U} (X : Cut u c p₀ D U) where
  open Cut X

  -- Theorem. ⟨u, Σ run⟩ = 0.
  chord-perp : dot u (sumV (run X)) ≡ 0ℚ
  chord-perp = trans (cancel-left c (dot u (sumV (run X)))) (trans (cong (λ z → z - c) eq) (Q.+-inverseʳ c))
    where
    eq : c + dot u (sumV (run X)) ≡ c
    eq = trans (cong (_+ dot u (sumV (run X))) (sym exit-line))
      (trans (sym (dot-add u (x₁ X) (sumV (run X))))
        (trans (cong (dot u) (chord X)) entry-line))

  -- Theorem. ⟨u,u⟩ > 0: a cut forces u ≠ 0.
  cut-norm-pos : 0ℚ < dot u u
  cut-norm-pos = norm-pos u q (add q ed) (Q.<-≤-trans (mid-out (start∈ (add q ed) (D₃ ++ U₁))) q-in)

  -- Theorem. If x₂ lies beyond x₁ along (u₂,−u₁), the chord follows the
  -- falling and precedes the rising vectors.
  cut-chord-position : 0ℚ ≤ along u (sumV (run X)) →
    (∀ x → dot u x ≤ 0ℚ → 0ℚ ≤ cross x (sumV (run X))) × (∀ y → 0ℚ ≤ dot u y → 0ℚ ≤ cross (sumV (run X)) y)
  cut-chord-position = chord-position {u} {sumV (run X)} cut-norm-pos chord-perp
