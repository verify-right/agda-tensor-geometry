{-# OPTIONS --safe --without-K #-}
-- Among three collinear points of the rational plane, one lies on the
-- segment between the other two.
--
-- Put p_a = (b−a)·(c−a), p_b = (a−b)·(c−b), p_c = (a−c)·(b−c). Then
--   p_a + p_b = ‖b−a‖²,  p_b + p_c = ‖c−b‖²,  p_c + p_a = ‖a−c‖²,
-- so at most one of the three is negative. If p_a, p_c ≥ 0 then
-- 0 ≤ p_a ≤ p_a + p_c = ‖c−a‖² and b lies on [a,c] (Arithmetic.Segment.between);
-- the other two cases are symmetric. Coincident points are handled by the
-- zero case, where the repeated point is an endpoint of the other segment.
module Arithmetic.CollinearBetween where

open import Arithmetic.ConvexSplit using (Point; diff)
open import Arithmetic.EuclidLength using (norm²; dot)
open import Arithmetic.Orientation
open import Arithmetic.Segment
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Data.Rational.Base using (ℚ; 0ℚ; 1ℚ; _+_; _-_; _*_; -_; _≤_; _<_)
import Data.Rational.Properties as Q
open import Data.Rational.Tactic.RingSolver using (solve-∀)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Relation.Binary.Definitions using (tri<; tri≈; tri>)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst)


seg-sym : ∀ {p q r} → Seg p q r → Seg q p r
seg-sym {p₁ , p₂} {q₁ , q₂} (t , 0≤t , t≤1 , refl) =
  (1ℚ - t) , 0≤1-t , 1-t≤1 , cong₂ _,_ (c p₁ q₁ t) (c p₂ q₂ t)
  where
  0≤1-t : 0ℚ ≤ 1ℚ - t
  0≤1-t = Q.≤-trans (Q.≤-reflexive (sym (Q.+-inverseʳ t))) (Q.+-monoˡ-≤ (- t) t≤1)
  1-t≤1 : 1ℚ - t ≤ 1ℚ
  1-t≤1 = Q.≤-trans (Q.+-monoʳ-≤ 1ℚ (Q.neg-antimono-≤ 0≤t)) (Q.≤-reflexive (go 1ℚ))
    where
    go : ∀ x → x + - 0ℚ ≡ x
    go = solve-∀
  c : ∀ p q t → p + t * (q - p) ≡ q + (1ℚ - t) * (p - q)
  c = solve-∀

private
  diff-zero : ∀ x y → x - y ≡ 0ℚ → x ≡ y
  diff-zero x y h = trans (sym (back x y)) (trans (cong (λ t → y + t) h) (Q.+-identityʳ y))
    where
    back : ∀ x y → y + (x - y) ≡ x
    back = solve-∀

  zero⇒≡ : ∀ p q → diff q p ≡ (0ℚ , 0ℚ) → q ≡ p
  zero⇒≡ (p₁ , p₂) (q₁ , q₂) h = cong₂ _,_ (diff-zero q₁ p₁ (cong proj₁ h)) (diff-zero q₂ p₂ (cong proj₂ h))

  dot-comm : ∀ v w → dot v w ≡ dot w v
  dot-comm (x₁ , y₁) (x₂ , y₂) = go x₁ y₁ x₂ y₂
    where
    go : ∀ x₁ y₁ x₂ y₂ → x₁ * x₂ + y₁ * y₂ ≡ x₂ * x₁ + y₂ * y₁
    go = solve-∀

  -- p_a + p_b = ‖b−a‖², etc., in the forms needed by `between`.
  sum-ab : ∀ a b c → dot (diff b a) (diff c a) + dot (diff a b) (diff c b) ≡ norm² (diff b a)
  sum-ab (a₁ , a₂) (b₁ , b₂) (c₁ , c₂) = go a₁ a₂ b₁ b₂ c₁ c₂
    where
    go : ∀ a₁ a₂ b₁ b₂ c₁ c₂ →
      (b₁ - a₁) * (c₁ - a₁) + (b₂ - a₂) * (c₂ - a₂) + ((a₁ - b₁) * (c₁ - b₁) + (a₂ - b₂) * (c₂ - b₂))
      ≡ (b₁ - a₁) * (b₁ - a₁) + (b₂ - a₂) * (b₂ - a₂)
    go = solve-∀

  sum-bc : ∀ a b c → dot (diff a b) (diff c b) + dot (diff a c) (diff b c) ≡ norm² (diff c b)
  sum-bc (a₁ , a₂) (b₁ , b₂) (c₁ , c₂) = go a₁ a₂ b₁ b₂ c₁ c₂
    where
    go : ∀ a₁ a₂ b₁ b₂ c₁ c₂ →
      (a₁ - b₁) * (c₁ - b₁) + (a₂ - b₂) * (c₂ - b₂) + ((a₁ - c₁) * (b₁ - c₁) + (a₂ - c₂) * (b₂ - c₂))
      ≡ (c₁ - b₁) * (c₁ - b₁) + (c₂ - b₂) * (c₂ - b₂)
    go = solve-∀

  sum-ca : ∀ a b c → dot (diff a c) (diff b c) + dot (diff b a) (diff c a) ≡ norm² (diff c a)
  sum-ca (a₁ , a₂) (b₁ , b₂) (c₁ , c₂) = go a₁ a₂ b₁ b₂ c₁ c₂
    where
    go : ∀ a₁ a₂ b₁ b₂ c₁ c₂ →
      (a₁ - c₁) * (b₁ - c₁) + (a₂ - c₂) * (b₂ - c₂) + ((b₁ - a₁) * (c₁ - a₁) + (b₂ - a₂) * (c₂ - a₂))
      ≡ (c₁ - a₁) * (c₁ - a₁) + (c₂ - a₂) * (c₂ - a₂)
    go = solve-∀

  -- x ≤ x + y for y ≥ 0, with the sum replaced by a given value.
  le-sum : ∀ {x y z} → 0ℚ ≤ y → x + y ≡ z → x ≤ z
  le-sum {x} {y} 0≤y refl = Q.≤-trans (Q.≤-reflexive (sym (Q.+-identityʳ x))) (Q.+-monoʳ-≤ x 0≤y)

  le-sum′ : ∀ {x y z} → 0ℚ ≤ x → x + y ≡ z → y ≤ z
  le-sum′ {x} {y} 0≤x refl = Q.≤-trans (Q.≤-reflexive (sym (Q.+-identityˡ y))) (Q.+-monoˡ-≤ y 0≤x)

  col-swap : ∀ a b c → orient a b c ≡ 0ℚ → orient a c b ≡ 0ℚ
  col-swap a b c h = trans (orient-swap′ a b c) (trans (cong -_ h) refl)

  col-cyc : ∀ a b c → orient a b c ≡ 0ℚ → orient b c a ≡ 0ℚ
  col-cyc a b c h = trans (sym (orient-cyclic a b c)) h

  neg-or-nonneg : ∀ x → x < 0ℚ ⊎ 0ℚ ≤ x
  neg-or-nonneg x with Q.<-cmp x 0ℚ
  ... | tri< x<0 _ _ = inj₁ x<0
  ... | tri≈ _ e _ = inj₂ (Q.≤-reflexive (sym e))
  ... | tri> _ _ 0<x = inj₂ (Q.<⇒≤ 0<x)

  -- x < 0 and x + y = z ≥ 0 give y ≥ 0.
  nonneg-from-sum : ∀ {x y z} → x < 0ℚ → 0ℚ ≤ z → x + y ≡ z → 0ℚ ≤ y
  nonneg-from-sum {x} {y} {z} x<0 0≤z e with Q.≤-total 0ℚ y
  ... | inj₁ 0≤y = 0≤y
  ... | inj₂ y≤0 = ⊥-elim (Q.≤⇒≯ 0≤z (subst (_< 0ℚ) e (subst (x + y <_) (Q.+-identityˡ 0ℚ) (Q.+-mono-<-≤ x<0 y≤0))))

  sum-comm : ∀ {x y z} → x + y ≡ z → y + x ≡ z
  sum-comm {x} {y} e = trans (Q.+-comm y x) e

  neg-neg-impossible : ∀ {x y z} → x < 0ℚ → y < 0ℚ → 0ℚ ≤ z → x + y ≡ z → ⊥
  neg-neg-impossible {x} {y} x<0 y<0 0≤z e =
    Q.≤⇒≯ 0≤z (subst (_< 0ℚ) e (subst (x + y <_) (Q.+-identityˡ 0ℚ) (Q.+-mono-< x<0 y<0)))

  pa pb pc : Point → Point → Point → ℚ
  pa a b c = dot (diff b a) (diff c a)
  pb a b c = dot (diff a b) (diff c b)
  pc a b c = dot (diff a c) (diff b c)

  -- b between a and c
  b-mid : ∀ a b c → orient a b c ≡ 0ℚ → 0ℚ ≤ pa a b c → 0ℚ ≤ pc a b c → Seg b c a ⊎ Seg c a b
  b-mid a b c col 0≤pa 0≤pc with zero-or-pos (diff c a)
  ... | inj₁ c-a≡0 = inj₁ (subst (Seg b c) (zero⇒≡ a c c-a≡0) (seg-right b c))
  ... | inj₂ 0<n = inj₂ (seg-sym {a} {c} {b} (between a c b 0<n (col-swap a b c col) 0≤pa (le-sum′ 0≤pc (sum-ca a b c))))

  -- a between b and c
  a-mid : ∀ a b c → orient a b c ≡ 0ℚ → 0ℚ ≤ pb a b c → 0ℚ ≤ pc a b c → Seg b c a ⊎ Seg c a b
  a-mid a b c col 0≤pb 0≤pc with zero-or-pos (diff c b)
  ... | inj₁ c-b≡0 = inj₂ (subst (Seg c a) (zero⇒≡ b c c-b≡0) (seg-left c a))
  ... | inj₂ 0<n = inj₁ (between b c a 0<n (col-cyc a b c col) 0≤pb (le-sum 0≤pc (sum-bc a b c)))

  -- c between a and b
  c-mid : ∀ a b c → orient a b c ≡ 0ℚ → 0ℚ ≤ pa a b c → 0ℚ ≤ pb a b c → Seg b c a ⊎ Seg a b c
  c-mid a b c col 0≤pa 0≤pb with zero-or-pos (diff b a)
  ... | inj₁ b-a≡0 = inj₁ (subst (Seg b c) (zero⇒≡ a b b-a≡0) (seg-left b c))
  ... | inj₂ 0<n = inj₂ (between a b c 0<n col (Q.≤-trans 0≤pa (Q.≤-reflexive (dot-comm (diff b a) (diff c a)))) (Q.≤-trans (Q.≤-reflexive (dot-comm (diff c a) (diff b a))) (le-sum 0≤pb (sum-ab a b c))))

-- One of the three collinear points lies between the other two.
collinear-between : ∀ a b c → orient a b c ≡ 0ℚ → Seg b c a ⊎ Seg c a b ⊎ Seg a b c
collinear-between a b c col with neg-or-nonneg (pa a b c) | neg-or-nonneg (pb a b c) | neg-or-nonneg (pc a b c)
... | inj₁ x | inj₁ y | _ = ⊥-elim (neg-neg-impossible x y (norm²-nonneg (diff b a)) (sum-ab a b c))
... | inj₁ x | _ | inj₁ z = ⊥-elim (neg-neg-impossible z x (norm²-nonneg (diff c a)) (sum-ca a b c))
... | _ | inj₁ y | inj₁ z = ⊥-elim (neg-neg-impossible y z (norm²-nonneg (diff c b)) (sum-bc a b c))
... | inj₁ x | inj₂ 0≤pb | inj₂ 0≤pc with a-mid a b c col 0≤pb 0≤pc
...   | inj₁ s = inj₁ s
...   | inj₂ s = inj₂ (inj₁ s)
collinear-between a b c col | inj₂ 0≤pa | inj₁ y | inj₂ 0≤pc with b-mid a b c col 0≤pa 0≤pc
... | inj₁ s = inj₁ s
... | inj₂ s = inj₂ (inj₁ s)
collinear-between a b c col | inj₂ 0≤pa | inj₂ 0≤pb | inj₁ z with c-mid a b c col 0≤pa 0≤pb
... | inj₁ s = inj₁ s
... | inj₂ s = inj₂ (inj₂ s)
collinear-between a b c col | inj₂ 0≤pa | inj₂ 0≤pb | inj₂ 0≤pc with b-mid a b c col 0≤pa 0≤pc
... | inj₁ s = inj₁ s
... | inj₂ s = inj₂ (inj₁ s)
