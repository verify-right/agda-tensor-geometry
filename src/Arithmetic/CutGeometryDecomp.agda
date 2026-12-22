{-# OPTIONS --safe --without-K #-}
-- A point of the hull of a union A ∪ B is a blend of a point of Hull A and a
-- point of Hull B.
--
-- `hull-split` : Hull (A ∪ B) x → x = P·y + N·z with P, N ≥ 0, P + N = 1,
-- y ∈ Hull A when P > 0 and z ∈ Hull B when N > 0. The points y, z
-- need not lie in the hulls when their weight is 0, so no hull has to be
-- nonempty. The induction on `Hull` merges two such blends with `merge`.
module Arithmetic.CutGeometryDecomp where

open import Arithmetic.ConvexSplit using (Point; Split; split; scale; add; module Blend)
open import Arithmetic.CutGeometry
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Product.Base using (_×_; _,_; ∃; proj₁; proj₂)
open import Data.Rational.Base using (ℚ; 0ℚ; 1ℚ; _+_; _*_; _≤_; _<_)
import Data.Rational.Properties as Q
open import Data.Rational.Tactic.RingSolver using (solve-∀)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Relation.Binary.Definitions using (tri<; tri≈; tri>)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong; cong₂; trans; sym; subst)

pt≡ : ∀ {p q : Point} → proj₁ p ≡ proj₁ q → proj₂ p ≡ proj₂ q → p ≡ q
pt≡ {_ , _} {_ , _} = cong₂ _,_

pos-or-zero : ∀ {m} → 0ℚ ≤ m → (0ℚ < m) ⊎ (m ≡ 0ℚ)
pos-or-zero {m} 0≤m with Q.<-cmp 0ℚ m
... | tri< p _ _ = inj₁ p
... | tri≈ _ e _ = inj₂ (sym e)
... | tri> _ _ n = ⊥-elim (Q.≤⇒≯ 0≤m n)

pos-factor : ∀ {u p} → 0ℚ ≤ p → 0ℚ < u * p → 0ℚ < p
pos-factor {u} {p} 0≤p h with pos-or-zero 0≤p
... | inj₁ q = q
... | inj₂ refl = ⊥-elim (Q.<-irrefl (sym (Q.*-zeroʳ u)) h)

nn-mul : ∀ {a b} → 0ℚ ≤ a → 0ℚ ≤ b → 0ℚ ≤ a * b
nn-mul {a} {b} 0≤a 0≤b = Q.≤-trans (Q.≤-reflexive (sym (Q.*-zeroʳ a)))
  (Q.*-monoˡ-≤-nonNeg a {{Data.Rational.Base.nonNegative 0≤a}} 0≤b)

private
  zero-r : ∀ m1 m2 a b → m2 ≡ 0ℚ → m1 * a + m2 * b ≡ (m1 + m2) * a
  zero-r m1 m2 a b refl = alg m1 a b
    where alg : ∀ m1 a b → m1 * a + 0ℚ * b ≡ (m1 + 0ℚ) * a
          alg = solve-∀

  zero-l : ∀ m1 m2 a b → m1 ≡ 0ℚ → m1 * a + m2 * b ≡ (m1 + m2) * b
  zero-l m1 m2 a b refl = alg m2 a b
    where alg : ∀ m2 a b → 0ℚ * a + m2 * b ≡ (0ℚ + m2) * b
          alg = solve-∀

-- Merge two weighted points of a convex set.
merge : ∀ {A : Point → Set} → Convex A → ∀ {m1 m2 y1 y2} → 0ℚ ≤ m1 → 0ℚ ≤ m2 →
  (0ℚ < m1 → A y1) → (0ℚ < m2 → A y2) →
  ∃ λ y → add (scale m1 y1) (scale m2 y2) ≡ scale (m1 + m2) y × (0ℚ < m1 + m2 → A y)
merge {A} conv {m1} {m2} {y1} {y2} h1 h2 A1 A2 = go (pos-or-zero h1) (pos-or-zero h2)
  where
  go : (0ℚ < m1) ⊎ (m1 ≡ 0ℚ) → (0ℚ < m2) ⊎ (m2 ≡ 0ℚ) →
    ∃ λ y → add (scale m1 y1) (scale m2 y2) ≡ scale (m1 + m2) y × (0ℚ < m1 + m2 → A y)
  go (inj₁ p1) (inj₁ p2) = Blend.mix s y1 y2 , sym (Blend.moment s y1 y2) ,
    (λ _ → conv s (A1 p1) (A2 p2))
    where s = split m1 m2 h1 h2
  go (inj₁ p1) (inj₂ z2) = y1 , pt≡ (zero-r m1 m2 _ _ z2) (zero-r m1 m2 _ _ z2) ,
    (λ _ → A1 p1)
  go (inj₂ z1) (inj₁ p2) = y2 , pt≡ (zero-l m1 m2 _ _ z1) (zero-l m1 m2 _ _ z1) ,
    (λ _ → A2 p2)
  go (inj₂ z1) (inj₂ z2) = y1 , pt≡ (zero-r m1 m2 _ _ z2) (zero-r m1 m2 _ _ z2) ,
    (λ p → ⊥-elim (Q.<-irrefl (sym (trans (cong₂ _+_ z1 z2) (Q.+-identityˡ 0ℚ))) p))

-- x = P·y + N·z, a point of A weighted by P and a point of B weighted by N.
record Decomp (A B : Point → Set) (x : Point) : Set where
  constructor decomp
  field
    P N : ℚ
    y z : Point
    P⁺ : 0ℚ ≤ P
    N⁺ : 0ℚ ≤ N
    unit : P + N ≡ 1ℚ
    blend : x ≡ add (scale P y) (scale N z)
    inA : 0ℚ < P → A y
    inB : 0ℚ < N → B z

private
  coord : ∀ u v P1 N1 P2 N2 y1 z1 y2 z2 y z →
    (u * P1) * y1 + (v * P2) * y2 ≡ ((u * P1) + (v * P2)) * y →
    (u * N1) * z1 + (v * N2) * z2 ≡ ((u * N1) + (v * N2)) * z →
    u * (P1 * y1 + N1 * z1) + v * (P2 * y2 + N2 * z2) ≡
    ((u * P1) + (v * P2)) * y + ((u * N1) + (v * N2)) * z
  coord u v P1 N1 P2 N2 y1 z1 y2 z2 y z ey ez =
    trans (regroup u v P1 N1 P2 N2 y1 z1 y2 z2) (cong₂ _+_ ey ez)
    where
    regroup : ∀ u v P1 N1 P2 N2 y1 z1 y2 z2 →
      u * (P1 * y1 + N1 * z1) + v * (P2 * y2 + N2 * z2) ≡
      ((u * P1) * y1 + (v * P2) * y2) + ((u * N1) * z1 + (v * N2) * z2)
    regroup = solve-∀

  unit-sum : ∀ u v P1 N1 P2 N2 → u + v ≡ 1ℚ → P1 + N1 ≡ 1ℚ → P2 + N2 ≡ 1ℚ →
    ((u * P1) + (v * P2)) + ((u * N1) + (v * N2)) ≡ 1ℚ
  unit-sum u v P1 N1 P2 N2 uv h1 h2 =
    trans (regroup u v P1 N1 P2 N2)
      (trans (cong₂ _+_ (cong (u *_) h1) (cong (v *_) h2))
        (trans (cong₂ _+_ (Q.*-identityʳ u) (Q.*-identityʳ v)) uv))
    where
    regroup : ∀ u v P1 N1 P2 N2 →
      ((u * P1) + (v * P2)) + ((u * N1) + (v * N2)) ≡ u * (P1 + N1) + v * (P2 + N2)
    regroup = solve-∀

nn-sum : ∀ {a b} → 0ℚ ≤ a → 0ℚ ≤ b → 0ℚ ≤ a + b
nn-sum {a} {b} 0≤a 0≤b = Q.≤-trans 0≤a (Q.≤-trans (Q.≤-reflexive (sym (Q.+-identityʳ a)))
  (Q.+-monoʳ-≤ a 0≤b))

mix-decomp : ∀ {A B : Point → Set} → Convex A → Convex B → ∀ {a b} (s : Split a b) {p q} →
  Decomp A B p → Decomp A B q → Decomp A B (Blend.mix s p q)
mix-decomp {A} {B} cA cB s {p} {q} D1 D2 =
  decomp (m1 + m2) (n1 + n2) y z (nn-sum m1⁺ m2⁺) (nn-sum n1⁺ n2⁺)
    (unit-sum u v D1.P D1.N D2.P D2.N unit D1.unit D2.unit)
    blend′ (proj₂ (proj₂ my)) (proj₂ (proj₂ mz))
  where
  open Split s
  module D1 = Decomp D1
  module D2 = Decomp D2
  m1 m2 n1 n2 : ℚ
  m1 = u * D1.P
  m2 = v * D2.P
  n1 = u * D1.N
  n2 = v * D2.N
  m1⁺ : 0ℚ ≤ m1
  m1⁺ = nn-mul left⁺ D1.P⁺
  m2⁺ : 0ℚ ≤ m2
  m2⁺ = nn-mul right⁺ D2.P⁺
  n1⁺ : 0ℚ ≤ n1
  n1⁺ = nn-mul left⁺ D1.N⁺
  n2⁺ : 0ℚ ≤ n2
  n2⁺ = nn-mul right⁺ D2.N⁺
  my : ∃ λ y → add (scale m1 D1.y) (scale m2 D2.y) ≡ scale (m1 + m2) y × (0ℚ < m1 + m2 → A y)
  my = merge cA {m1} {m2} {D1.y} {D2.y} m1⁺ m2⁺
    (λ h → D1.inA (pos-factor {u} D1.P⁺ h)) (λ h → D2.inA (pos-factor {v} D2.P⁺ h))
  mz : ∃ λ z → add (scale n1 D1.z) (scale n2 D2.z) ≡ scale (n1 + n2) z × (0ℚ < n1 + n2 → B z)
  mz = merge cB {n1} {n2} {D1.z} {D2.z} n1⁺ n2⁺
    (λ h → D1.inB (pos-factor {u} D1.N⁺ h)) (λ h → D2.inB (pos-factor {v} D2.N⁺ h))
  y z : Point
  y = proj₁ my
  z = proj₁ mz
  blend′ : Blend.mix s p q ≡ add (scale (m1 + m2) y) (scale (n1 + n2) z)
  blend′ = trans (cong₂ (Blend.mix s) D1.blend D2.blend)
    (pt≡ (coord u v D1.P D1.N D2.P D2.N _ _ _ _ _ _ (cong proj₁ (proj₁ (proj₂ my))) (cong proj₁ (proj₁ (proj₂ mz))))
         (coord u v D1.P D1.N D2.P D2.N _ _ _ _ _ _ (cong proj₂ (proj₁ (proj₂ my))) (cong proj₂ (proj₁ (proj₂ mz)))))

hull-split : ∀ {A B : Point → Set} {x} → Hull (λ g → A g ⊎ B g) x → Decomp (Hull A) (Hull B) x
hull-split {x = x} (gen (inj₁ a)) = decomp 1ℚ 0ℚ x x (Q.nonNegative⁻¹ 1ℚ) Q.≤-refl (Q.+-identityʳ 1ℚ)
  (pt≡ (alg _) (alg _)) (λ _ → gen a) (λ h → ⊥-elim (Q.<-irrefl refl h))
  where alg : ∀ x → x ≡ 1ℚ * x + 0ℚ * x
        alg = solve-∀
hull-split {x = x} (gen (inj₂ b)) = decomp 0ℚ 1ℚ x x Q.≤-refl (Q.nonNegative⁻¹ 1ℚ) (Q.+-identityˡ 1ℚ)
  (pt≡ (alg _) (alg _)) (λ h → ⊥-elim (Q.<-irrefl refl h)) (λ _ → gen b)
  where alg : ∀ x → x ≡ 0ℚ * x + 1ℚ * x
        alg = solve-∀
hull-split (mix s hp hq) = mix-decomp mix mix s (hull-split hp) (hull-split hq)
