{-# OPTIONS --safe --without-K #-}
-- Weighted crossings and their behaviour under blending.
--
-- `IsX m n p q c` says (m + n)·c = m·p + n·q: c is the blend of p and q
-- with weights proportional to m and n. For a cut form f and points p, q
-- with f p ≥ 0 ≥ f q, the crossing of [p, q] with f = 0 is the blend with
-- m = −f q and n = f p (Arithmetic.CutIntersection.Cut).
--
-- Central projection: if y₁, y₂ have weights α₁, α₂ against a fixed point
-- e with fixed weight m > 0, and c₁, c₂ are the crossings, then the crossing
-- of  mix s y₁ y₂  with e is  mix s′ c₁ c₂  for explicit weights s′.
-- (`cross-mix`; the projection of a segment from a point onto a line is the
-- segment between the projected endpoints.)
module Arithmetic.CutGeometryCross where

open import Arithmetic.ConvexSplit using (Point; Split; split; scale; add; module Blend)
open import Arithmetic.CutGeometryDecomp using (pt≡; nn-mul; nn-sum)
open import Data.Product.Base using (_×_; _,_; ∃; proj₁; proj₂)
open import Data.Rational.Base using (ℚ; 0ℚ; 1ℚ; _+_; _*_; _≤_; _<_)
import Data.Rational.Properties as Q
open import Data.Rational.Tactic.RingSolver using (solve-∀)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong; cong₂; trans; sym; subst)

IsX : ℚ → ℚ → Point → Point → Point → Set
IsX m n p q c = scale (m + n) c ≡ add (scale m p) (scale n q)

-- A crossing exists for nonnegative weights.
exists-X : ∀ {m n} → 0ℚ ≤ m → 0ℚ ≤ n → ∀ p q → ∃ λ c → IsX m n p q c
exists-X {m} {n} hm hn p q = Blend.mix s p q , Blend.moment s p q
  where s = split m n hm hn

IsX-sym : ∀ {m n p q c} → IsX m n p q c → IsX n m q p c
IsX-sym {m} {n} {p} {q} {c} h = pt≡ (coord (cong proj₁ h)) (coord (cong proj₂ h))
  where
  coord : ∀ {x y z} → (m + n) * x ≡ m * y + n * z → (n + m) * x ≡ n * z + m * y
  coord {x} {y} {z} h = trans (cong (_* x) (Q.+-comm n m)) (trans h (Q.+-comm (m * y) (n * z)))

IsX-mass : ∀ {m m′ n n′ p q c} → m ≡ m′ → n ≡ n′ → IsX m n p q c → IsX m′ n′ p q c
IsX-mass refl refl h = h

private
  cancel : ∀ {t a b} → 0ℚ < t → t * a ≡ t * b → a ≡ b
  cancel {t} {a} {b} 0<t h = Q.≤-antisym
    (Q.*-cancelˡ-≤-pos t {{Data.Rational.Base.positive 0<t}} (Q.≤-reflexive h))
    (Q.*-cancelˡ-≤-pos t {{Data.Rational.Base.positive 0<t}} (Q.≤-reflexive (sym h)))

-- The crossing is unique when the total weight is positive.
IsX-unique : ∀ {m n p q c c′} → 0ℚ < m + n → IsX m n p q c → IsX m n p q c′ → c ≡ c′
IsX-unique 0<t h h′ = pt≡ (cancel 0<t (trans (cong proj₁ h) (sym (cong proj₁ h′))))
                          (cancel 0<t (trans (cong proj₂ h) (sym (cong proj₂ h′))))

private
  cp-scalar : ∀ u v α1 α2 m y1 y2 e c1 c2 r → u + v ≡ 1ℚ →
    (m + α1) * c1 ≡ m * y1 + α1 * e → (m + α2) * c2 ≡ m * y2 + α2 * e →
    ((u * (α1 + m)) + (v * (α2 + m))) * r ≡ (u * (α1 + m)) * c1 + (v * (α2 + m)) * c2 →
    (m + (u * α1 + v * α2)) * r ≡ m * (u * y1 + v * y2) + (u * α1 + v * α2) * e
  cp-scalar u v α1 α2 m y1 y2 e c1 c2 r uv h1 h2 hr =
    trans (cong (_* r) msum)
      (trans hr
        (trans (cong₂ _+_ (trans (by1 u α1 m c1) (cong (u *_) h1)) (trans (by1 v α2 m c2) (cong (v *_) h2)))
          (reg u v α1 α2 m y1 y2 e)))
    where
    ms : ∀ u v α1 α2 m → (u * (α1 + m)) + (v * (α2 + m)) ≡ (u * α1 + v * α2) + m * (u + v)
    ms = solve-∀
    fin : ∀ X m → X + m * 1ℚ ≡ m + X
    fin = solve-∀
    msum : m + (u * α1 + v * α2) ≡ (u * (α1 + m)) + (v * (α2 + m))
    msum = sym (trans (ms u v α1 α2 m) (trans (cong (λ t → (u * α1 + v * α2) + m * t) uv) (fin _ m)))
    by1 : ∀ u α1 m c → (u * (α1 + m)) * c ≡ u * ((m + α1) * c)
    by1 = solve-∀
    reg : ∀ u v α1 α2 m y1 y2 e →
      u * (m * y1 + α1 * e) + v * (m * y2 + α2 * e) ≡ m * (u * y1 + v * y2) + (u * α1 + v * α2) * e
    reg = solve-∀

-- Central projection of a blend.
cross-mix : ∀ {a b} (s : Split a b) {y1 y2 e c1 c2 : Point} {m α1 α2 : ℚ} →
  (h1 : 0ℚ ≤ α1) (h2 : 0ℚ ≤ α2) (hm : 0ℚ ≤ m) →
  IsX m α1 y1 e c1 → IsX m α2 y2 e c2 →
  let open Split s
      s′ = split (u * (α1 + m)) (v * (α2 + m))
             (nn-mul left⁺ (nn-sum h1 hm)) (nn-mul right⁺ (nn-sum h2 hm))
  in IsX m (u * α1 + v * α2) (Blend.mix s y1 y2) e (Blend.mix s′ c1 c2)
cross-mix s {y1} {y2} {e} {c1} {c2} {m} {α1} {α2} h1 h2 hm X1 X2 =
  pt≡ (cp-scalar u v α1 α2 m _ _ _ _ _ _ unit (cong proj₁ X1) (cong proj₁ X2) (cong proj₁ mom))
      (cp-scalar u v α1 α2 m _ _ _ _ _ _ unit (cong proj₂ X1) (cong proj₂ X2) (cong proj₂ mom))
  where
  open Split s
  s′ = split (u * (α1 + m)) (v * (α2 + m))
             (nn-mul left⁺ (nn-sum h1 hm)) (nn-mul right⁺ (nn-sum h2 hm))
  mom = Blend.moment s′ c1 c2

-- A crossing with a zero weight is the other point.
IsX-zero-left : ∀ {n p q c} → 0ℚ < n → IsX 0ℚ n p q c → c ≡ q
IsX-zero-left {n} {p} {q} {c} 0<n h = pt≡ (coord {proj₁ p} {proj₁ q} {proj₁ c} (cong proj₁ h)) (coord {proj₂ p} {proj₂ q} {proj₂ c} (cong proj₂ h))
  where
  coord : ∀ {a b c} → (0ℚ + n) * c ≡ 0ℚ * a + n * b → c ≡ b
  coord {a} {b} {c} e = cancel 0<n
    (trans (cong (_* c) (sym (Q.+-identityˡ n)))
      (trans e (trans (cong (_+ n * b) (Q.*-zeroˡ a)) (Q.+-identityˡ _))))

IsX-zero-right : ∀ {m p q c} → 0ℚ < m → IsX m 0ℚ p q c → c ≡ p
IsX-zero-right {m} {p} {q} {c} 0<m h = IsX-zero-left {m} {q} {p} {c} 0<m (IsX-sym {m} {0ℚ} {p} {q} {c} h)
