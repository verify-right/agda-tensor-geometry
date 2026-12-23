{-# OPTIONS --safe --without-K #-}
-- Points on a line are ordered by a projection: if a, b, c lie on a common
-- line of direction d ≠ 0 and ⟨d, a⟩ ≤ ⟨d, c⟩ ≤ ⟨d, b⟩, then c ∈ [a, b].
--
-- Eto, The Integers We Thought We Knew, Lemma A.9: the seam sites lie
-- between the seam extremes. Proof by Lagrange's identity
--   |d|² ⟨u, v⟩ = ⟨d, u⟩⟨d, v⟩ + (d × u)(d × v),
-- with u = c − a, v = b − a and d × u = d × v = 0: then |d|²⟨u, v⟩ = αβ and
-- |d|²|v|² = β² for α = ⟨d, u⟩ ≤ β = ⟨d, v⟩, which gives 0 ≤ ⟨u, v⟩ ≤ |v|².
-- Collinearity of a, b, c follows from |d|² (u × v) = α (d × v) − β (d × u).
module Arithmetic.LineBetween where

open import Arithmetic.ConvexSplit using (Point; diff)
open import Arithmetic.EuclidLength using (norm²; dot)
open import Arithmetic.Orientation
open import Arithmetic.ProjectionChain using (cross)
open import Arithmetic.Segment
open import Data.Product.Base using (_×_; _,_)
open import Data.Rational.Base using (ℚ; 0ℚ; _+_; _-_; _*_; _≤_; _<_; positive; nonNegative)
import Data.Rational.Properties as Q
open import Data.Rational.Tactic.RingSolver using (solve-∀)
open import Data.Sum.Base using (inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst)

private
  lagrange : ∀ d₁ d₂ u₁ u₂ v₁ v₂ →
    (d₁ * d₁ + d₂ * d₂) * (u₁ * v₁ + u₂ * v₂) ≡
    (d₁ * u₁ + d₂ * u₂) * (d₁ * v₁ + d₂ * v₂) + (d₁ * u₂ - d₂ * u₁) * (d₁ * v₂ - d₂ * v₁)
  lagrange = solve-∀

  collin : ∀ d₁ d₂ u₁ u₂ v₁ v₂ →
    (d₁ * d₁ + d₂ * d₂) * (u₁ * v₂ - u₂ * v₁) ≡
    (d₁ * u₁ + d₂ * u₂) * (d₁ * v₂ - d₂ * v₁) - (d₁ * v₁ + d₂ * v₂) * (d₁ * u₂ - d₂ * u₁)
  collin = solve-∀

  vec₁ : ∀ d₁ d₂ u₁ u₂ → (d₁ * d₁ + d₂ * d₂) * u₁ ≡ (d₁ * u₁ + d₂ * u₂) * d₁ - d₂ * (d₁ * u₂ - d₂ * u₁)
  vec₁ = solve-∀

  vec₂ : ∀ d₁ d₂ u₁ u₂ → (d₁ * d₁ + d₂ * d₂) * u₂ ≡ (d₁ * u₁ + d₂ * u₂) * d₂ + d₁ * (d₁ * u₂ - d₂ * u₁)
  vec₂ = solve-∀

  nn* : ∀ {a b} → 0ℚ ≤ a → 0ℚ ≤ b → 0ℚ ≤ a * b
  nn* {a} {b} ha hb = Q.nonNegative⁻¹ (a * b) {{Q.nonNeg*nonNeg⇒nonNeg a {{nonNegative ha}} b {{nonNegative hb}}}}

  plus0 : ∀ x y → x + 0ℚ * y ≡ x
  plus0 = solve-∀

  step : ∀ {x t y} → t ≡ 0ℚ → x + t * y ≡ x
  step {x} {.0ℚ} {y} refl = plus0 x y

  sub0 : ∀ {p x q y} → x ≡ 0ℚ → y ≡ 0ℚ → p * x - q * y ≡ 0ℚ
  sub0 {p} {.0ℚ} {q} {.0ℚ} refl refl = go p q
    where
    go : ∀ p q → p * 0ℚ - q * 0ℚ ≡ 0ℚ
    go = solve-∀

  vsub : ∀ {a x z w} → a ≡ 0ℚ → x ≡ 0ℚ → a * z - w * x ≡ 0ℚ
  vsub {a} {x} {z} {w} refl refl = go z w
    where
    go : ∀ z w → 0ℚ * z - w * 0ℚ ≡ 0ℚ
    go = solve-∀

  vadd : ∀ {a x z w} → a ≡ 0ℚ → x ≡ 0ℚ → a * z + w * x ≡ 0ℚ
  vadd {a} {x} {z} {w} refl refl = go z w
    where
    go : ∀ z w → 0ℚ * z + w * 0ℚ ≡ 0ℚ
    go = solve-∀

  -- N * x = 0 with N > 0 gives x = 0.
  cancel0 : ∀ {N} x → 0ℚ < N → N * x ≡ 0ℚ → x ≡ 0ℚ
  cancel0 {N} x 0<N e = Q.≤-antisym
    (Q.*-cancelˡ-≤-pos N {{positive 0<N}} (Q.≤-trans (Q.≤-reflexive e) (Q.≤-reflexive (sym (Q.*-zeroʳ N)))))
    (Q.*-cancelˡ-≤-pos N {{positive 0<N}} (Q.≤-trans (Q.≤-reflexive (Q.*-zeroʳ N)) (Q.≤-reflexive (sym e))))

  -- N * x ≤ N * y gives x ≤ y.
  cancel≤ : ∀ {N x y} → 0ℚ < N → N * x ≤ N * y → x ≤ y
  cancel≤ {N} 0<N h = Q.*-cancelˡ-≤-pos N {{positive 0<N}} h

line-seg : ∀ d a b c → 0ℚ < norm² d →
  cross d (diff b a) ≡ 0ℚ → cross d (diff c a) ≡ 0ℚ →
  0ℚ ≤ dot d (diff c a) → dot d (diff c a) ≤ dot d (diff b a) → Seg a b c
line-seg d@(d₁ , d₂) a@(a₁ , a₂) b@(b₁ , b₂) c@(c₁ , c₂) 0<N cv cu 0≤α α≤β with zero-or-pos (diff b a)
... | inj₂ 0<nv = between a b c 0<nv col 0≤uv uv≤vv
  where
  u₁ = c₁ - a₁
  u₂ = c₂ - a₂
  v₁ = b₁ - a₁
  v₂ = b₂ - a₂
  N = norm² d
  α = dot d (u₁ , u₂)
  β = dot d (v₁ , v₂)
  col : orient a b c ≡ 0ℚ
  col = cancel0 _ 0<N (trans (collin d₁ d₂ v₁ v₂ u₁ u₂) (sub0 {p = β} {q = α} cu cv))
  αβ : N * (u₁ * v₁ + u₂ * v₂) ≡ α * β
  αβ = trans (lagrange d₁ d₂ u₁ u₂ v₁ v₂) (step cu)
  ββ : N * (v₁ * v₁ + v₂ * v₂) ≡ β * β
  ββ = trans (lagrange d₁ d₂ v₁ v₂ v₁ v₂) (step cv)
  0≤β : 0ℚ ≤ β
  0≤β = Q.≤-trans 0≤α α≤β
  0≤uv : 0ℚ ≤ dot (diff c a) (diff b a)
  0≤uv = cancel≤ 0<N (Q.≤-trans (Q.≤-reflexive (Q.*-zeroʳ N)) (Q.≤-trans (nn* 0≤α 0≤β) (Q.≤-reflexive (sym αβ))))
  uv≤vv : dot (diff c a) (diff b a) ≤ norm² (diff b a)
  uv≤vv = cancel≤ 0<N (Q.≤-trans (Q.≤-reflexive αβ)
    (Q.≤-trans (Q.*-monoʳ-≤-nonNeg β {{nonNegative 0≤β}} α≤β) (Q.≤-reflexive (sym ββ))))
... | inj₁ v≡0 = subst (Seg a b) (sym c≡a) (seg-left a b)
  where
  u₁ = c₁ - a₁
  u₂ = c₂ - a₂
  α = dot d (u₁ , u₂)
  β≡0 : dot d (diff b a) ≡ 0ℚ
  β≡0 = trans (cong (dot d) v≡0) (go d₁ d₂)
    where
    go : ∀ d₁ d₂ → d₁ * 0ℚ + d₂ * 0ℚ ≡ 0ℚ
    go = solve-∀
  α≡0 : α ≡ 0ℚ
  α≡0 = Q.≤-antisym (Q.≤-trans α≤β (Q.≤-reflexive β≡0)) 0≤α
  u₁≡0 : u₁ ≡ 0ℚ
  u₁≡0 = cancel0 u₁ 0<N (trans (vec₁ d₁ d₂ u₁ u₂) (vsub {z = d₁} {w = d₂} α≡0 cu))
  u₂≡0 : u₂ ≡ 0ℚ
  u₂≡0 = cancel0 u₂ 0<N (trans (vec₂ d₁ d₂ u₁ u₂) (vadd {z = d₂} {w = d₁} α≡0 cu))
  c≡a : c ≡ a
  c≡a = diff≡0⇒≡ c a (cong₂ _,_ u₁≡0 u₂≡0)
