{-# OPTIONS --safe --without-K #-}
-- Eto, The Integers We Thought We Knew, Corollary A.4(c).
-- https://hexagonmath.org/pdf/2612.04265v1#page=44
-- Normalize two rational masses. If both vanish, either endpoint
-- represents their zero moment. We choose the second.
module Arithmetic.ConvexSplit where

open import Data.Rational.Base using (ℚ; 0ℚ; 1ℚ; _+_; _-_; _*_; _≤_; 1/_;
  nonNegative; positive)
import Data.Rational.Properties as Q
open import Data.Product.Base using (_×_; _,_)
open import Relation.Binary.Definitions using (tri<; tri≈; tri>)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong; cong₂; trans; sym)
open import Data.Empty using (⊥-elim)

record Split (a b : ℚ) : Set where
  constructor parts
  field
    u v : ℚ
    left⁺ : 0ℚ ≤ u
    right⁺ : 0ℚ ≤ v
    unit : u + v ≡ 1ℚ
    left-mass : (a + b) * u ≡ a
    right-mass : (a + b) * v ≡ b

sum⁺ : ∀ {a b} → 0ℚ ≤ a → 0ℚ ≤ b → 0ℚ ≤ a + b
sum⁺ x y = Q.≤-trans (Q.≤-reflexive (sym (Q.+-identityˡ 0ℚ))) (Q.+-mono-≤ x y)

split : ∀ a b → 0ℚ ≤ a → 0ℚ ≤ b → Split a b
split a b ha hb with Q.<-cmp (a + b) 0ℚ
... | tri< neg _ _ = ⊥-elim (Q.≤⇒≯ (sum⁺ ha hb) neg)
... | tri≈ _ eq _ = parts 0ℚ 1ℚ Q.≤-refl (Q.nonNegative⁻¹ 1ℚ)
    (Q.+-identityˡ 1ℚ) (trans (Q.*-zeroʳ (a + b)) az)
    (trans (Q.*-identityʳ (a + b)) (trans (cong (_+ b) (sym az)) (Q.+-identityˡ b)))
  where
  az : 0ℚ ≡ a
  az = Q.≤-antisym ha (Q.≤-trans (Q.≤-reflexive (sym (Q.+-identityʳ a)))
    (Q.≤-trans (Q.+-monoʳ-≤ a hb) (Q.≤-reflexive eq)))
... | tri> _ _ pos = parts (r * a) (r * b) (nn a ha) (nn b hb)
    (trans (sym (Q.*-distribˡ-+ r a b)) (Q.*-inverseˡ t {{nz}})) (recover a) (recover b)
  where
  t = a + b
  nz = Q.pos⇒nonZero t {{positive pos}}
  r = (1/ t) {{nz}}
  nn : ∀ x → 0ℚ ≤ x → 0ℚ ≤ r * x
  nn x h = Q.nonNegative⁻¹ (r * x) {{Q.nonNeg*nonNeg⇒nonNeg
    r {{Q.pos⇒nonNeg r {{Q.1/pos⇒pos t {{positive pos}}}}}} x {{nonNegative h}}}}
  recover : ∀ x → t * (r * x) ≡ x
  recover x = trans (sym (Q.*-assoc t r x))
    (trans (cong (_* x) (Q.*-inverseʳ t {{nz}})) (Q.*-identityˡ x))

Point = ℚ × ℚ

scale : ℚ → Point → Point
scale a (x , y) = a * x , a * y

add diff : Point → Point → Point
add (x , y) (z , w) = x + z , y + w
diff (x , y) (z , w) = x - z , y - w

module Blend {a b} (s : Split a b) where
  open Split s
  mix : Point → Point → Point
  mix p q = add (scale u p) (scale v q)

  moment : ∀ p q → scale (a + b) (mix p q) ≡ add (scale a p) (scale b q)
  moment (x , y) (z , w) = cong₂ _,_ (coord x z) (coord y w)
    where
    coord : ∀ x y → (a + b) * (u * x + v * y) ≡ a * x + b * y
    coord x y = trans (Q.*-distribˡ-+ (a + b) (u * x) (v * y))
      (cong₂ _+_ (trans (sym (Q.*-assoc (a + b) u x)) (cong (_* x) left-mass))
                 (trans (sym (Q.*-assoc (a + b) v y)) (cong (_* y) right-mass)))

  private
    open import Data.Rational.Tactic.RingSolver using (solve-∀)
    first : ∀ i j x y → i * x + j * y - (i + j) * x ≡ j * (y - x)
    first = solve-∀
    second : ∀ i j x y → (i + j) * y - (i * x + j * y) ≡ i * (y - x)
    second = solve-∀
    whole : ∀ x → (u + v) * x ≡ x
    whole x = trans (cong (_* x) unit) (Q.*-identityˡ x)

  from-left : ∀ p q → diff (mix p q) p ≡ scale v (diff q p)
  from-left (x , y) (z , w) = cong₂ _,_ (step x z) (step y w)
    where
    step : ∀ x y → u * x + v * y - x ≡ v * (y - x)
    step x y = trans (cong (λ t → u * x + v * y - t) (sym (whole x))) (first u v x y)

  to-right : ∀ p q → diff q (mix p q) ≡ scale u (diff q p)
  to-right (x , y) (z , w) = cong₂ _,_ (step x z) (step y w)
    where
    step : ∀ x y → y - (u * x + v * y) ≡ u * (y - x)
    step x y = trans (cong (λ t → t - (u * x + v * y)) (sym (whole y))) (second u v x y)
