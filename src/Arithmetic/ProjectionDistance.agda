{-# OPTIONS --safe --without-K #-}
-- A separating rational plane metric from the projection norm.
-- The lower estimate is uniform in direction and needs no compactness.
module Arithmetic.ProjectionDistance where

open import Arithmetic.OrderedDomain using (module Lemmas)
open import Arithmetic.RationalOrderedDomain using (ℚ-domain)
open Lemmas ℚ-domain using (nonneg-sub)
open import Arithmetic.AbsSecondDifference using (y≤∣y∣; -y≤∣y∣)
open import Arithmetic.CrossingNorm
open import Arithmetic.CrossingSupport
open import Arithmetic.ConvexSplit using (Point; add; diff; scale)
open import Arithmetic.PointGroup using (opposite)
open import Arithmetic.RationalSquareOrder using (mul⁺)
open import Data.Rational.Base using (ℚ; 0ℚ; 1ℚ; ½; _+_; _-_; -_; _*_; _≤_; ∣_∣)
open import Data.Rational.Tactic.RingSolver using (solve-∀)
import Data.Rational.Properties as Q
open import Data.Product.Base using (_,_; _×_; proj₁; proj₂)
open import Data.Sum.Base using (inj₁; inj₂)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; cong; cong₂; trans; sym)

radius : Point → ℚ
radius (x , y) = ∣ x ∣ + ∣ y ∣

dist : Point → Point → ℚ
dist p q = norm (diff q p)

even : ∀ p → norm (opposite p) ≡ norm p
even (x , y) = trans (cong norm (cong₂ _,_ (neg x) (neg y)))
  (trans (homogeneous (- 1ℚ) (x , y)) (Q.*-identityˡ (norm (x , y))))
  where
  neg : ∀ x → - x ≡ - 1ℚ * x
  neg = solve-∀

radius-even : ∀ p → radius (opposite p) ≡ radius p
radius-even (x , y) = cong₂ _+_ (Q.∣-p∣≡∣p∣ x) (Q.∣-p∣≡∣p∣ y)

dist-move : ∀ p v → dist p (add p v) ≡ norm v
dist-move (a , b) (x , y) = cong norm (cong₂ _,_ (cancel a x) (cancel b y))
  where
  cancel : ∀ a x → a + x - a ≡ x
  cancel = solve-∀

dist-even : ∀ p q → dist (opposite p) (opposite q) ≡ dist p q
dist-even (a , b) (x , y) = trans (cong norm (cong₂ _,_ (e x a) (e y b)))
  (even (x - a , y - b))
  where
  e : ∀ x a → - x - (- a) ≡ - (x - a)
  e = solve-∀

dist-triangle : ∀ p q r → dist p r ≤ dist p q + dist q r
dist-triangle (a , b) (c , d) (x , y) = Q.≤-trans
  (Q.≤-reflexive (cong norm (cong₂ _,_ (via a c x) (via b d y))))
  (triangle (c - a , d - b) (x - c , y - d))
  where
  via : ∀ a c x → x - a ≡ c - a + (x - c)
  via = solve-∀

private
  north : ∀ x y → 0ℚ ≤ y → (∣ x ∣ ≤ norm (x , y)) × (∣ y ∣ ≤ norm (x , y))
  north x y nn = (by-sign x) , Q.≤-trans (Q.≤-reflexive (Q.0≤p⇒∣p∣≡p nn))
    (Q.≤-trans (Q.≤-reflexive (flat x y))
      (support 0ℚ (Q.nonPositive⁻¹ (- ½) , Q.nonNegative⁻¹ ½) x y nn))
    where
    flat : ∀ x y → y ≡ (0ℚ + 0ℚ) * x + (1ℚ - 0ℚ * 0ℚ) * y
    flat = solve-∀
    ends : - ½ ≤ ½
    ends = Q.≤-trans (Q.nonPositive⁻¹ (- ½)) (Q.nonNegative⁻¹ ½)
    positive : ∀ x y → x + vertical * y ≡ (½ + ½) * x + (1ℚ - ½ * ½) * y
    positive = solve-∀
    negative : ∀ x y → - x + vertical * y ≡ (- ½ + - ½) * x + (1ℚ - (- ½) * (- ½)) * y
    negative = solve-∀
    grow : ∀ u → u ≤ u + vertical * y
    grow u = Q.≤-trans (Q.≤-reflexive (sym (Q.+-identityʳ u)))
      (Q.+-monoʳ-≤ u (mul⁺ (Q.nonNegative⁻¹ vertical) nn))
    by-sign : ∀ z → ∣ z ∣ ≤ norm (z , y)
    by-sign z with Q.∣p∣≡p∨∣p∣≡-p z
    ... | inj₁ eq = Q.≤-trans (Q.≤-reflexive eq) (Q.≤-trans (grow z)
      (Q.≤-trans (Q.≤-reflexive (positive z y)) (support ½ (ends , Q.≤-refl) z y nn)))
    ... | inj₂ eq = Q.≤-trans (Q.≤-reflexive eq) (Q.≤-trans (grow (- z))
      (Q.≤-trans (Q.≤-reflexive (negative z y)) (support (- ½) (Q.≤-refl , ends) z y nn)))

coercive : ∀ x y → (∣ x ∣ ≤ norm (x , y)) × (∣ y ∣ ≤ norm (x , y))
coercive x y with Q.≤-total 0ℚ y
... | inj₁ h = north x y h
... | inj₂ h = down x (proj₁ bound) , down y (proj₂ bound)
  where
  bound = north (- x) (- y) (Q.neg-antimono-≤ h)
  down : ∀ t → ∣ - t ∣ ≤ norm (- x , - y) → ∣ t ∣ ≤ norm (x , y)
  down t le = Q.≤-trans (Q.≤-reflexive (sym (Q.∣-p∣≡∣p∣ t)))
    (Q.≤-trans le (Q.≤-reflexive (even (x , y))))

dist-sym : ∀ p q → dist p q ≡ dist q p
dist-sym (a , b) (x , y) = trans (cong norm (cong₂ _,_ (flip x a) (flip y b)))
  (even (a - x , b - y))
  where
  flip : ∀ x a → x - a ≡ - (a - x)
  flip = solve-∀

dist-self : ∀ p → dist p p ≡ 0ℚ
dist-self (x , y) = cong norm (cong₂ _,_ (Q.+-inverseʳ x) (Q.+-inverseʳ y))

separates : ∀ p q → dist p q ≡ 0ℚ → p ≡ q
separates (x , y) (a , b) eq = cong₂ _,_ (same a x (proj₁ bound)) (same b y (proj₂ bound))
  where
  bound = coercive (a - x) (b - y)
  target = norm (a - x , b - y)
  same : ∀ a x → ∣ a - x ∣ ≤ target → x ≡ a
  same a x h = Q.≤-antisym (nonneg-sub {x} {a} (Q.≤-trans (Q.neg-antimono-≤
    (Q.≤-trans (-y≤∣y∣ (a - x)) le)) (Q.≤-reflexive (nn (a - x))))) (nonneg-sub {a} {x}
    (Q.≤-trans (Q.neg-antimono-≤ (Q.≤-trans (y≤∣y∣ (a - x)) le))
      (Q.≤-reflexive (flip a x))))
    where
    nn : ∀ x → - (- x) ≡ x
    nn = solve-∀
    le = Q.≤-trans h (Q.≤-reflexive eq)
    flip : ∀ a x → - (a - x) ≡ x - a
    flip = solve-∀
