{-# OPTIONS --safe --without-K #-}
-- Euclidean lengths as witnesses, and the length laws that the cutting
-- step consumes.
--
-- A length of a rational vector is not rational, so it is never computed.
-- `IsLength v ℓ` records a square root of the squared norm of v:
--   0 ≤ ℓ   and   ℓ² = v₁² + v₂².
-- Every fact below is an ordered-field argument from these two equations
-- (as in Arithmetic.EuclidNewton), so it holds in any ordered field. Over ℚ
-- the witnesses exist only for rational-distance configurations (for
-- example Pythagorean triples); the lemmas then discharge, for the three
-- pairs involved, what `pair-length` of Arithmetic.CutSiteHull asks of d.
--
--   sqrt-unique        0 ≤ a, 0 ≤ b, a² = b²  imply  a = b
--   sqrt-monotone      0 ≤ a, 0 ≤ b, a² ≤ b²  imply  a ≤ b
--   lagrange           (v·v)(w·w) − (v·w)² = (v₁w₂ − v₂w₁)²
--   triangle           ‖v + w‖ ≤ ‖v‖ + ‖w‖             (Minkowski, planar)
--   scale-length       ‖k v‖ = k ‖v‖ for 0 ≤ k
--   segment-lengths    ‖p − mix‖ + ‖mix − q‖ = ‖p − q‖ for a blend
-- References: Lagrange's identity, e.g. Wikipedia "Lagrange's identity";
-- the triangle inequality argument is the Cauchy–Schwarz proof of
-- Minkowski's inequality.
module Arithmetic.EuclidLength where

open import Arithmetic.ConvexSplit using (Point; Split; module Blend; diff; scale; add)
open import Arithmetic.EuclidNewton using (square-nonneg)
open import Data.Product.Base using (_,_)
open import Data.Rational.Base using (ℚ; 0ℚ; 1ℚ; _+_; _-_; _*_; _≤_; _<_; NonNegative; nonNegative; positive)
import Data.Rational.Properties as Q
open import Data.Rational.Tactic.RingSolver using (solve-∀)
open import Data.Sum.Base using (inj₁; inj₂)
open import Relation.Binary.Definitions using (tri<; tri≈; tri>)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong; cong₂; trans; sym; subst)
open import Data.Empty using (⊥-elim)

norm² : Point → ℚ
norm² (x , y) = x * x + y * y

dot : Point → Point → ℚ
dot (x , y) (z , w) = x * z + y * w

-- A square root of norm², nonnegative.
record IsLength (v : Point) (ℓ : ℚ) : Set where
  field
    nonneg : 0ℚ ≤ ℓ
    square : ℓ * ℓ ≡ norm² v
open IsLength

private
  nn : ∀ {a} → 0ℚ ≤ a → NonNegative a
  nn h = nonNegative h

  mul⁺ : ∀ {a b} → 0ℚ ≤ a → 0ℚ ≤ b → 0ℚ ≤ a * b
  mul⁺ {a} {b} ha hb = Q.nonNegative⁻¹ (a * b)
    {{Q.nonNeg*nonNeg⇒nonNeg a {{nn ha}} b {{nn hb}}}}

  add⁺ : ∀ {a b} → 0ℚ ≤ a → 0ℚ ≤ b → 0ℚ ≤ a + b
  add⁺ ha hb = Q.≤-trans (Q.≤-reflexive (sym (Q.+-identityˡ 0ℚ))) (Q.+-mono-≤ ha hb)

sqrt-monotone : ∀ {a b} → 0ℚ ≤ a → 0ℚ ≤ b → a * a ≤ b * b → a ≤ b
sqrt-monotone {a} {b} ha hb h with Q.<-cmp b a
... | tri> _ _ a<b = Q.<⇒≤ a<b
... | tri≈ _ b≡a _ = Q.≤-reflexive (sym b≡a)
... | tri< b<a _ _ = ⊥-elim (Q.≤⇒≯ h strict)
  where
  a>0 : 0ℚ < a
  a>0 = Q.≤-<-trans hb b<a
  strict : b * b < a * a
  strict = Q.≤-<-trans (Q.*-monoʳ-≤-nonNeg b {{nn hb}} b≤a)
    (Q.*-monoʳ-<-pos a {{positive a>0}} b<a)
    where b≤a = Q.<⇒≤ b<a

sqrt-unique : ∀ {a b} → 0ℚ ≤ a → 0ℚ ≤ b → a * a ≡ b * b → a ≡ b
sqrt-unique ha hb eq = Q.≤-antisym
  (sqrt-monotone ha hb (Q.≤-reflexive eq))
  (sqrt-monotone hb ha (Q.≤-reflexive (sym eq)))

length-unique : ∀ {v a b} → IsLength v a → IsLength v b → a ≡ b
length-unique A B = sqrt-unique (nonneg A) (nonneg B) (trans (square A) (sym (square B)))

-- Lagrange's identity in coordinates.
lagrange : ∀ x₁ y₁ x₂ y₂ →
  norm² (x₁ , y₁) * norm² (x₂ , y₂) - dot (x₁ , y₁) (x₂ , y₂) * dot (x₁ , y₁) (x₂ , y₂)
  ≡ (x₁ * y₂ - x₂ * y₁) * (x₁ * y₂ - x₂ * y₁)
lagrange = go
  where
  go : ∀ x₁ y₁ x₂ y₂ →
    (x₁ * x₁ + y₁ * y₁) * (x₂ * x₂ + y₂ * y₂) - (x₁ * x₂ + y₁ * y₂) * (x₁ * x₂ + y₁ * y₂)
    ≡ (x₁ * y₂ - x₂ * y₁) * (x₁ * y₂ - x₂ * y₁)
  go = solve-∀

-- Cauchy–Schwarz from IsLength witnesses: v·w ≤ ‖v‖‖w‖.
dot-le : ∀ {v w a b} → IsLength v a → IsLength w b → dot v w ≤ a * b
dot-le {x₁ , y₁} {x₂ , y₂} {a} {b} A B with Q.≤-total (dot (x₁ , y₁) (x₂ , y₂)) 0ℚ
... | inj₁ d≤0 = Q.≤-trans d≤0 (mul⁺ (nonneg A) (nonneg B))
... | inj₂ 0≤d = sqrt-monotone 0≤d (mul⁺ (nonneg A) (nonneg B)) sq
  where
  d = dot (x₁ , y₁) (x₂ , y₂)
  cr = x₁ * y₂ - x₂ * y₁
  prod : (a * b) * (a * b) ≡ norm² (x₁ , y₁) * norm² (x₂ , y₂)
  prod = trans (swap a b) (cong₂ _*_ (square A) (square B))
    where
    swap : ∀ a b → (a * b) * (a * b) ≡ (a * a) * (b * b)
    swap = solve-∀
  sq : d * d ≤ (a * b) * (a * b)
  sq = Q.≤-trans (Q.≤-trans (Q.≤-reflexive (sym (Q.+-identityʳ (d * d))))
         (Q.≤-trans (Q.+-monoʳ-≤ (d * d) (square-nonneg cr))
           (Q.≤-reflexive back)))
         (Q.≤-reflexive (sym prod))
    where
    back : d * d + cr * cr ≡ norm² (x₁ , y₁) * norm² (x₂ , y₂)
    back = trans (cong (d * d +_) (sym (lagrange x₁ y₁ x₂ y₂)))
             (plusminus (d * d) (norm² (x₁ , y₁) * norm² (x₂ , y₂)))
      where
      plusminus : ∀ x y → x + (y - x) ≡ y
      plusminus = solve-∀

private
  expand : ∀ v w → norm² (add v w) ≡ norm² v + norm² w + (dot v w + dot v w)
  expand (x₁ , y₁) (x₂ , y₂) = go x₁ y₁ x₂ y₂
    where
    go : ∀ x₁ y₁ x₂ y₂ → (x₁ + x₂) * (x₁ + x₂) + (y₁ + y₂) * (y₁ + y₂)
      ≡ (x₁ * x₁ + y₁ * y₁) + (x₂ * x₂ + y₂ * y₂) + ((x₁ * x₂ + y₁ * y₂) + (x₁ * x₂ + y₁ * y₂))
    go = solve-∀

  square-sum : ∀ a b → (a + b) * (a + b) ≡ a * a + b * b + ((a * b) + (a * b))
  square-sum = solve-∀

-- Triangle inequality ‖v + w‖ ≤ ‖v‖ + ‖w‖ from witnesses.
triangle : ∀ {v w a b c} → IsLength v a → IsLength w b → IsLength (add v w) c →
  c ≤ a + b
triangle {v} {w} {a} {b} {c} A B C = sqrt-monotone (nonneg C) (add⁺ (nonneg A) (nonneg B)) sq
  where
  sq : c * c ≤ (a + b) * (a + b)
  sq = Q.≤-trans (Q.≤-reflexive (trans (square C) (expand v w)))
    (Q.≤-trans
      (Q.≤-reflexive (cong (_+ (dot v w + dot v w))
        (cong₂ _+_ (sym (square A)) (sym (square B)))))
      (Q.≤-trans (Q.+-monoʳ-≤ (a * a + b * b) (Q.+-mono-≤ (dot-le A B) (dot-le A B)))
        (Q.≤-reflexive (sym (square-sum a b)))))

-- Scaling a vector by k ≥ 0 scales its length.
scale-length : ∀ {v a} k → 0ℚ ≤ k → IsLength v a → IsLength (scale k v) (k * a)
scale-length {x , y} {a} k 0≤k A = record
  { nonneg = mul⁺ 0≤k (nonneg A)
  ; square = trans (rearr k a) (trans (cong ((k * k) *_) (square A)) (norm-scale k x y))
  }
  where
  rearr : ∀ k a → (k * a) * (k * a) ≡ (k * k) * (a * a)
  rearr = solve-∀
  norm-scale : ∀ k x y → (k * k) * (x * x + y * y) ≡ (k * x) * (k * x) + (k * y) * (k * y)
  norm-scale = solve-∀

-- Lengths along a blend. With mix = u p + v q and u + v = 1,
-- p − mix = v (p − q) and mix − q = u (p − q).
module _ {a b} (s : Split a b) where
  open Split s
  open Blend s using (mix)

  private
    near-coord : ∀ x z → x - (u * x + v * z) ≡ v * (x - z)
    near-coord x z = trans (aux u v x z)
      (trans (cong (λ t → v * (x - z) + t * x) zero) (trans (cong (v * (x - z) +_) (Q.*-zeroˡ x)) (Q.+-identityʳ _)))
      where
      aux : ∀ u v x z → x - (u * x + v * z) ≡ v * (x - z) + (1ℚ - (u + v)) * x
      aux = solve-∀
      zero : 1ℚ - (u + v) ≡ 0ℚ
      zero = trans (cong (1ℚ -_) unit) (Q.+-inverseʳ 1ℚ)

    far-coord : ∀ x z → (u * x + v * z) - z ≡ u * (x - z)
    far-coord x z = trans (aux u v x z)
      (trans (cong (λ t → u * (x - z) + t * z) zero) (trans (cong (u * (x - z) +_) (Q.*-zeroˡ z)) (Q.+-identityʳ _)))
      where
      aux : ∀ u v x z → (u * x + v * z) - z ≡ u * (x - z) + ((u + v) - 1ℚ) * z
      aux = solve-∀
      zero : (u + v) - 1ℚ ≡ 0ℚ
      zero = trans (cong (_- 1ℚ) unit) (Q.+-inverseʳ 1ℚ)

    near-vec : ∀ p q → diff p (mix p q) ≡ scale v (diff p q)
    near-vec (x , y) (z , w) = cong₂ _,_ (near-coord x z) (near-coord y w)

    far-vec : ∀ p q → diff (mix p q) q ≡ scale u (diff p q)
    far-vec (x , y) (z , w) = cong₂ _,_ (far-coord x z) (far-coord y w)

  -- The lengths of the two parts are the shares v and u of the whole.
  near-length : ∀ p q {l l₁} → IsLength (diff p q) l → IsLength (diff p (mix p q)) l₁ →
    l₁ ≡ v * l
  near-length p q L L₁ = length-unique L₁
    (subst (λ t → IsLength t _) (sym (near-vec p q)) (scale-length v right⁺ L))

  far-length : ∀ p q {l l₂} → IsLength (diff p q) l → IsLength (diff (mix p q) q) l₂ →
    l₂ ≡ u * l
  far-length p q L L₂ = length-unique L₂
    (subst (λ t → IsLength t _) (sym (far-vec p q)) (scale-length u left⁺ L))

  -- Segment equality for lengths: ℓ(p,mix) + ℓ(mix,q) = ℓ(p,q).
  segment-lengths : ∀ p q {l l₁ l₂} → IsLength (diff p q) l →
    IsLength (diff p (mix p q)) l₁ → IsLength (diff (mix p q) q) l₂ → l₁ + l₂ ≡ l
  segment-lengths p q {l} L L₁ L₂ =
    trans (cong₂ _+_ (near-length p q L L₁) (far-length p q L L₂))
      (trans (comm v u l) (trans (cong (_* l) unit) (Q.*-identityˡ l)))
    where
    comm : ∀ v u l → v * l + u * l ≡ (u + v) * l
    comm = solve-∀
