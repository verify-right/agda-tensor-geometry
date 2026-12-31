{-# OPTIONS --safe --without-K #-}
-- On the upper half plane the projection norm is the maximum of
-- 2rx + (1−r²)y over −1/2 ≤ r ≤ 1/2. For y > 0 its maximizer is x/y
-- clamped to this interval. At y = 0 choose one of the endpoints.
module Arithmetic.CrossingSupport where

open import Arithmetic.CrossingMesh hiding (left; right)
open import Arithmetic.CrossingIntegral
open import Arithmetic.CrossingNorm
open import Arithmetic.ConvexSplit using (Point; scale)
open import Arithmetic.EdgeCrossing using (sub-nonNeg)
open import Arithmetic.AbsSecondDifference using (y≤∣y∣; -y≤∣y∣)
open import Arithmetic.RationalSquareOrder using (mul⁺; add⁺; square≥0)
open import Arithmetic.OrderedDomain using (module Lemmas)
open import Arithmetic.RationalOrderedDomain using (ℚ-domain)
open Lemmas ℚ-domain using (nonneg-sub)
open import Data.Rational.Base using
  (ℚ; 0ℚ; 1ℚ; ½; _+_; _-_; -_; _*_; _≤_; 1/_; ∣_∣; nonNegative; ≢-nonZero)
import Data.Rational.Properties as Q
open import Data.Rational.Tactic.RingSolver using (solve-∀)
open import Data.Product.Base using (_×_; _,_; ∃; proj₁; proj₂)
open import Data.Sum.Base using (inj₁; inj₂)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; cong; cong₂; trans; sym; subst)
open import Relation.Nullary.Decidable.Core using (yes; no; Dec)

Inside : ℚ → Set
Inside r = - ½ ≤ r × r ≤ ½

line : ℚ → ℚ → ℚ → ℚ
line r x y = (r + r) * x + (1ℚ - r * r) * y

private
  neg-neg : ∀ t → - (- t) ≡ t
  neg-neg = solve-∀

  ends : - ½ ≤ ½
  ends = Q.≤-trans (Q.nonPositive⁻¹ (- ½)) (Q.nonNegative⁻¹ ½)

  exact-one : ∀ x → norm (x , 1ℚ) ≡
    vertical + (antiderivative (- x) ½ - antiderivative (- x) (- ½))
  exact-one x = trans (sym (sample-exact t (x , 1ℚ) cx))
    (cong (vertical +_) (trans (area-cong t {λ u → ∣ x + u * 1ℚ ∣} {λ u → ∣ u - (- x) ∣}
      (λ u → cong ∣_∣ (move x u))) (distance-area t (- x) c)))
    where
    p = x , 1ℚ
    t = insert (cross p) (insert (- x) (cell ends))
    cx = insert-here (cross p) (insert (- x) (cell ends))
    c = insert-old {p = - x} (cross p) (insert (- x) (cell ends)) (insert-here (- x) (cell ends))
    move : ∀ x u → x + u * 1ℚ ≡ u - (- x)
    move = solve-∀

  expand : ∀ x a b → ∣ ½ - (- x) ∣ ≡ a → ∣ - ½ - (- x) ∣ ≡ b →
    norm (x , 1ℚ) ≡ vertical + (½ * ((½ - (- x)) * a) - ½ * ((- ½ - (- x)) * b))
  expand x ._ ._ refl refl = exact-one x

  right : ∀ x → ½ ≤ x → norm (x , 1ℚ) ≡ line ½ x 1ℚ
  right x h = trans (expand x _ _ (after (Q.≤-trans (Q.neg-antimono-≤ h) ends))
                                   (after (Q.neg-antimono-≤ h))) (finish x)
    where
    finish : ∀ x →
      vertical + (½ * ((½ - (- x)) * (½ - (- x))) - ½ * ((- ½ - (- x)) * (- ½ - (- x)))) ≡
      (½ + ½) * x + (1ℚ - ½ * ½) * 1ℚ
    finish = solve-∀

  left : ∀ x → x ≤ - ½ → norm (x , 1ℚ) ≡ line (- ½) x 1ℚ
  left x h = trans (expand x _ _ (before le) (before (Q.≤-trans ends le))) (finish x)
    where
    le = Q.≤-trans (Q.≤-reflexive (sym (neg-neg ½))) (Q.neg-antimono-≤ h)
    finish : ∀ x →
      vertical + (½ * ((½ - (- x)) * (- (½ - (- x)))) - ½ * ((- ½ - (- x)) * (- (- ½ - (- x))))) ≡
      (- ½ + - ½) * x + (1ℚ - (- ½) * (- ½)) * 1ℚ
    finish = solve-∀

quadratic : ∀ x → Inside x → norm (x , 1ℚ) ≡ 1ℚ + x * x
quadratic x (lo , hi) = trans (expand x _ _ (after le) (before (Q.neg-antimono-≤ hi))) (finish x)
  where
  le = Q.≤-trans (Q.neg-antimono-≤ lo) (Q.≤-reflexive (neg-neg ½))
  finish : ∀ x →
    vertical + (½ * ((½ - (- x)) * (½ - (- x))) - ½ * ((- ½ - (- x)) * (- (- ½ - (- x))))) ≡
    1ℚ + x * x
  finish = solve-∀

patch : ∀ x → ∣ x ∣ ≤ ½ → norm (x , 1ℚ) ≡ 1ℚ + x * x
patch x h = quadratic x (Q.≤-trans (Q.neg-antimono-≤ (Q.≤-trans (-y≤∣y∣ x) h))
  (Q.≤-reflexive (neg-neg x)) , Q.≤-trans (y≤∣y∣ x) h)

-- The last component records the sign of the residual at a maximizing
-- slope. It also covers y = 0 without division or a choice of derivative.
Contact : ℚ → ℚ → Set
Contact x y = ∃ λ r → Inside r × (norm (x , y) ≡ line r x y) ×
  (∀ t → Inside t → 0ℚ ≤ (r - t) * (x - r * y))

private
  high : ∀ x y → ½ * y ≤ x → norm (x , y) ≡ line ½ x y → Contact x y
  high x y h e = ½ , (ends , Q.≤-refl) , e ,
    λ t it → mul⁺ (sub-nonNeg (proj₂ it)) (sub-nonNeg h)

  low : ∀ x y → x ≤ - ½ * y → norm (x , y) ≡ line (- ½) x y → Contact x y
  low x y h e = - ½ , (Q.≤-refl , ends) , e , λ t it →
    Q.≤-trans (mul⁺ (sub-nonNeg (proj₁ it)) (sub-nonNeg h))
      (Q.≤-reflexive (flip (- ½) t x y))
    where
    flip : ∀ r t x y → (t - r) * (r * y - x) ≡ (r - t) * (x - r * y)
    flip = solve-∀

  middle : ∀ r y → Inside r → norm (r * y , y) ≡ line r (r * y) y → Contact (r * y) y
  middle r y ir e = r , ir , e , λ t _ →
    Q.≤-reflexive (sym (trans (cong ((r - t) *_) (Q.+-inverseʳ (r * y))) (Q.*-zeroʳ (r - t))))

  one : ∀ x → Contact x 1ℚ
  one x with x Q.≤? - ½
  ... | yes lo = low x 1ℚ lo (left x lo)
  ... | no lo with ½ Q.≤? x
  ...   | yes hi = high x 1ℚ hi (right x hi)
  ...   | no hi = x , inside , trans (quadratic x inside) (touch x) ,
      λ t _ → Q.≤-reflexive (zero x t)
    where
    inside = Q.<⇒≤ (Q.≰⇒> lo) , Q.<⇒≤ (Q.≰⇒> hi)
    touch : ∀ x → 1ℚ + x * x ≡ (x + x) * x + (1ℚ - x * x) * 1ℚ
    touch = solve-∀
    zero : ∀ x t → 0ℚ ≡ (x - t) * (x - x * 1ℚ)
    zero = solve-∀

  horizontal : ∀ x → Contact x 0ℚ
  horizontal x with Q.≤-total 0ℚ x
  ... | inj₁ h = high x 0ℚ h (trans (Q.+-identityˡ ∣ x ∣) (trans (Q.0≤p⇒∣p∣≡p h) (e x)))
    where e : ∀ x → x ≡ (½ + ½) * x + (1ℚ - ½ * ½) * 0ℚ
          e = solve-∀
  ... | inj₂ h = low x 0ℚ h (trans (Q.+-identityˡ ∣ x ∣) (trans (sym (Q.∣-p∣≡∣p∣ x))
      (trans (Q.0≤p⇒∣p∣≡p (Q.neg-antimono-≤ h)) (e x))))
    where e : ∀ x → - x ≡ (- ½ + - ½) * x + (1ℚ - (- ½) * (- ½)) * 0ℚ
          e = solve-∀

  scale-contact : ∀ z y → 0ℚ ≤ y → Contact z 1ℚ → Contact (y * z) y
  scale-contact z y nn (r , ir , hit , h) = r , ir , touch , λ t it →
    Q.≤-trans (mul⁺ nn (h t it)) (Q.≤-reflexive (move y z r t))
    where
    ll : ∀ y r z → y * ((r + r) * z + (1ℚ - r * r) * 1ℚ) ≡
          (r + r) * (y * z) + (1ℚ - r * r) * y
    ll = solve-∀
    touch : norm (y * z , y) ≡ line r (y * z) y
    touch = trans (cong (λ u → norm (y * z , u)) (sym (Q.*-identityʳ y)))
      (trans (homogeneous y (z , 1ℚ))
        (trans (cong₂ _*_ (Q.0≤p⇒∣p∣≡p nn) hit) (ll y r z)))
    move : ∀ y z r t → y * ((r - t) * (z - r * 1ℚ)) ≡ (r - t) * (y * z - r * y)
    move = solve-∀

contact : ∀ x y → 0ℚ ≤ y → Contact x y
contact x y nn = choose x y nn (y Q.≟ 0ℚ)
  where
  choose : ∀ x y → 0ℚ ≤ y → Dec (y ≡ 0ℚ) → Contact x y
  choose x .0ℚ _ (yes refl) = horizontal x
  choose x y nn (no ne) = subst (λ u → Contact u y) cancel (scale-contact z y nn (one z))
    where
    inv = (1/ y) {{≢-nonZero ne}}
    z = inv * x
    cancel = trans (sym (Q.*-assoc y inv x))
      (trans (cong (_* x) (Q.*-inverseʳ y {{≢-nonZero ne}})) (Q.*-identityˡ x))

support : ∀ r → Inside r → ∀ x y → 0ℚ ≤ y → line r x y ≤ norm (x , y)
support r ir x y nn with contact x y nn
... | s , _ , hit , h = Q.≤-trans (nonneg-sub {line r x y} {line s x y}
    (Q.≤-trans (add⁺ (mul⁺ (square≥0 (s - r)) nn) (add⁺ (h r ir) (h r ir)))
      (Q.≤-reflexive (gap s r x y)))) (Q.≤-reflexive (sym hit))
  where
  gap : ∀ s r x y → (s - r) * (s - r) * y +
     ((s - r) * (x - s * y) + (s - r) * (x - s * y)) ≡
     ((s + s) * x + (1ℚ - s * s) * y) - ((r + r) * x + (1ℚ - r * r) * y)
  gap = solve-∀

-- The excess over a supporting line is controlled by one squared
-- transverse displacement. This estimate remains valid outside the patch.
upper-error : ∀ r x y → 0ℚ ≤ y →
  y * (norm (x , y) - line r x y) ≤ (x - r * y) * (x - r * y)
upper-error r x y nn with contact x y nn
... | s , _ , hit , _ = Q.≤-trans (Q.≤-reflexive (cong (λ v → y * (v - line r x y)) hit))
  (nonneg-sub {y * (line s x y - line r x y)} {(x - r * y) * (x - r * y)}
    (Q.≤-trans (square≥0 (x - s * y)) (Q.≤-reflexive (gap s r x y))))
  where
  gap : ∀ s r x y → (x - s * y) * (x - s * y) ≡
     (x - r * y) * (x - r * y) -
     y * (((s + s) * x + (1ℚ - s * s) * y) - ((r + r) * x + (1ℚ - r * r) * y))
  gap = solve-∀
