{-# OPTIONS --safe --without-K #-}
-- A constructive specialization of Seminorm.exists_nearly_straight_paths.
-- https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/ForMathlib/Convex/SecondOrder.lean#L76
--
-- One pair of endpoints works for the whole rational ball |x|+|y| ≤ B.
-- Orient the requested displacement northwards. Let L_r be a supporting
-- line attaining the norm at that displacement v. Take w = (rM,M).
-- The detour through p, p+v between -w and w+v is at most 2B²/(M-B).
module Arithmetic.UniformStraightPath where

open import Arithmetic.CrossingNorm
open import Arithmetic.CrossingSupport
open import Arithmetic.ProjectionDistance
open import Arithmetic.ConvexSplit using (Point; add; diff; scale)
open import Arithmetic.PointGroup using (opposite)
open import Arithmetic.EdgeCrossing using (sub-nonNeg)
open import Arithmetic.AbsSecondDifference using (-y≤∣y∣)
open import Arithmetic.RationalSquareOrder using (mul⁺; add⁺; square≥0; sq-le; sq-neg)
open import Data.Rational.Base using
  (ℚ; 0ℚ; 1ℚ; ½; _+_; _-_; -_; _*_; _≤_; _<_; 1/_; ∣_∣; nonNegative; positive; >-nonZero)
import Data.Rational.Properties as Q
open import Data.Rational.Tactic.RingSolver using (solve-∀)
open import Data.Product.Base using (_×_; _,_; ∃; proj₁; proj₂)
open import Data.Sum.Base using (inj₁; inj₂)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; cong; cong₂; trans; sym; subst)

private
  open Q.≤-Reasoning

  bounded : ∀ {r} → Inside r → ∣ r ∣ ≤ 1ℚ
  bounded {r} (lo , hi) with Q.∣p∣≡p∨∣p∣≡-p r
  ... | inj₁ eq = Q.≤-trans (Q.≤-reflexive eq) (Q.≤-trans hi half)
    where half : ½ ≤ 1ℚ
          half = Q.≤-trans (Q.≤-reflexive (sym (Q.+-identityʳ ½)))
            (Q.+-monoʳ-≤ ½ (Q.nonNegative⁻¹ ½))
  ... | inj₂ eq = Q.≤-trans (Q.≤-reflexive eq) (Q.≤-trans (Q.neg-antimono-≤ lo)
    (Q.≤-trans (Q.≤-reflexive (sym (Q.+-identityʳ ½))) (Q.+-monoʳ-≤ ½ (Q.nonNegative⁻¹ ½))))

  transverse : ∀ r → Inside r → ∀ x y → ∣ x - r * y ∣ ≤ radius (x , y)
  transverse r ir x y = Q.≤-trans (Q.∣p-q∣≤∣p∣+∣q∣ x (r * y)) (Q.+-monoʳ-≤ ∣ x ∣
    (Q.≤-trans (Q.≤-reflexive (Q.∣p*q∣≡∣p∣*∣q∣ r y))
      (Q.≤-trans (Q.*-monoʳ-≤-nonNeg ∣ y ∣ {{nonNegative (Q.0≤∣p∣ y)}} (bounded {r} ir))
        (Q.≤-reflexive (Q.*-identityˡ ∣ y ∣)))))

  square : ∀ x → x * x ≡ ∣ x ∣ * ∣ x ∣
  square x with Q.∣p∣≡p∨∣p∣≡-p x
  ... | inj₁ e = cong₂ _*_ (sym e) (sym e)
  ... | inj₂ e = trans (sym (sq-neg x)) (cong₂ _*_ (sym e) (sym e))

  away : ∀ h B x y → radius (x , y) ≤ B → h ≤ h + B + y
  away h B x y hB = begin
    h                 ≡⟨ sym (Q.+-identityʳ h) ⟩
    h + 0ℚ            ≡⟨ cong (h +_) (sym (Q.+-inverseˡ y)) ⟩
    h + (- y + y)     ≤⟨ Q.+-monoʳ-≤ h (Q.+-monoˡ-≤ y abs) ⟩
    h + (B + y)       ≡⟨ sym (Q.+-assoc h B y) ⟩
    h + B + y         ∎
    where
    abs : - y ≤ B
    abs = Q.≤-trans (-y≤∣y∣ y) (Q.≤-trans (Q.≤-reflexive (sym (Q.+-identityˡ ∣ y ∣)))
      (Q.≤-trans (Q.+-monoˡ-≤ ∣ y ∣ (Q.0≤∣p∣ x)) hB))

  slack : ℚ → Point → ℚ
  slack r (x , y) = norm (x , y) - line r x y

  one-side : ∀ r → Inside r → ∀ h B → 0ℚ ≤ h → ∀ p → radius p ≤ B →
    let M = h + B in h * slack r (add (r * M , M) p) ≤ B * B
  one-side r ir h B nn (x , y) bp = begin
    h * slack r z       ≤⟨ Q.*-monoʳ-≤-nonNeg (slack r z) {{nonNegative pos}} (away h B x y bp) ⟩
    Y * slack r z       ≤⟨ upper-error r X Y north ⟩
    (X - r * Y) * (X - r * Y) ≡⟨ cong₂ _*_ (shift r M x y) (shift r M x y) ⟩
    (x - r * y) * (x - r * y) ≡⟨ square (x - r * y) ⟩
    ∣ x - r * y ∣ * ∣ x - r * y ∣
      ≤⟨ sq-le (Q.0≤∣p∣ (x - r * y)) (Q.≤-trans (transverse r ir x y) bp) ⟩
    B * B ∎
    where
    M = h + B
    X = r * M + x
    Y = M + y
    z = X , Y
    north : 0ℚ ≤ Y
    north = Q.≤-trans nn (away h B x y bp)
    pos = sub-nonNeg (support r ir X Y north)
    shift : ∀ r M x y → r * M + x - r * (M + y) ≡ x - r * y
    shift = solve-∀

  reach : ∀ B η → 0ℚ < η → ∃ λ h → 0ℚ < h × (B * B + B * B ≤ h * η)
  reach B η pe = h , pos , bound
    where
    C = B * B + B * B
    d = (1/ η) {{>-nonZero pe}}
    h = 1ℚ + C * d
    pos : 0ℚ < h
    pos = Q.+-mono-<-≤ (Q.positive⁻¹ 1ℚ) (mul⁺ (add⁺ (square≥0 B) (square≥0 B))
      (Q.<⇒≤ (Q.positive⁻¹ d {{Q.1/pos⇒pos η {{positive pe}}}})))
    bound : C ≤ h * η
    bound = Q.≤-trans (Q.≤-reflexive (sym (Q.+-identityˡ C))) (Q.≤-trans
      (Q.+-monoˡ-≤ C (Q.<⇒≤ pe)) (Q.≤-reflexive (sym (trans (Q.*-distribʳ-+ η 1ℚ (C * d))
        (cong₂ _+_ (Q.*-identityˡ η) (trans (Q.*-assoc C d η)
          (trans (cong (C *_) (Q.*-inverseˡ η {{>-nonZero pe}})) (Q.*-identityʳ C))))))))

  L : ℚ → Point → ℚ
  L r (x , y) = line r x y

  linear : ∀ r p q → L r (add p q) ≡ L r p + L r q
  linear r (x , y) (a , b) = go r x y a b
    where
    go : ∀ r x y a b →
      (r + r) * (x + a) + (1ℚ - r * r) * (y + b) ≡
      ((r + r) * x + (1ℚ - r * r) * y) + ((r + r) * a + (1ℚ - r * r) * b)
    go = solve-∀

  cancel : ∀ w p v → add (add (add w p) v) (add w (opposite p)) ≡
    diff (add w v) (opposite w)
  cancel (x , y) (a , b) (u , v) = cong₂ _,_ (go x a u) (go y b v)
    where
    go : ∀ x a v → (x + a + v) + (x + - a) ≡ x + v - (- x)
    go = solve-∀

  sum-lines : ∀ r w p v → L r (add w p) + L r v + L r (add w (opposite p)) ≡
    L r (diff (add w v) (opposite w))
  sum-lines r w p v = trans (cong (_+ L r (add w (opposite p))) (sym (linear r (add w p) v)))
    (trans (sym (linear r (add (add w p) v) (add w (opposite p)))) (cong (L r) (cancel w p v)))

  sum-norms : ∀ r w p v → norm v ≡ L r v →
    dist (opposite w) p + norm v + dist (add p v) (add w v) ≡
    L r (diff (add w v) (opposite w)) + (slack r (add w p) + slack r (add w (opposite p)))
  sum-norms r w@(x , y) p@(a , b) v@(u , t) hit = trans
    (cong₂ _+_ (cong₂ _+_ (cong norm (cong₂ _,_ (flip x a) (flip y b))) hit)
      (cong norm (cong₂ _,_ (shift x a u) (shift y b t))))
    (trans (go (norm F) (L r F) (L r v) (norm G) (L r G))
      (cong (_+ (slack r F + slack r G)) (sum-lines r w p v)))
    where
    F = add w p
    G = add w (opposite p)
    flip : ∀ x a → a - (- x) ≡ x + a
    flip = solve-∀
    shift : ∀ x a u → x + u - (a + u) ≡ x + - a
    shift = solve-∀
    go : ∀ f a v g b → f + v + g ≡ a + v + b + ((f - a) + (g - b))
    go = solve-∀

Straight : Point → ℚ → ℚ → Point → Point → Set
Straight v B η e e′ = ∀ p → radius p ≤ B →
  dist e p + norm v + dist (add p v) e′ ≤ dist e e′ + η

private
  northward : ∀ x y → 0ℚ ≤ y → ∀ B η → 0ℚ ≤ B → 0ℚ < η →
    ∃ λ e → ∃ λ e′ → Straight (x , y) B η e e′
  northward x y nn B η nb pe = choose (contact x y nn) (reach B η pe)
    where
    choose : Contact x y → (∃ λ h → 0ℚ < h × (B * B + B * B ≤ h * η)) →
      ∃ λ e → ∃ λ e′ → Straight (x , y) B η e e′
    choose (r , ir , hit , _) (h , ph , cap) = opposite w , add w v , path
      where
      M = h + B
      w = r * M , M
      v = x , y
      delta = diff (add w v) (opposite w)
      nm = add⁺ (Q.<⇒≤ ph) nb
      sy : 0ℚ ≤ M + y - (- M)
      sy = add⁺ (add⁺ nm nn) (Q.neg-antimono-≤ (Q.neg-antimono-≤ nm))
      price : L r delta ≤ norm delta
      price = support r ir (proj₁ delta) (proj₂ delta) sy
      path : Straight v B η (opposite w) (add w v)
      path p bp = Q.≤-trans (Q.≤-reflexive (sum-norms r w p v hit))
        (Q.+-mono-≤ price (Q.*-cancelˡ-≤-pos h {{positive ph}}
          (Q.≤-trans (Q.≤-reflexive (Q.*-distribˡ-+ h (slack r (add w p)) (slack r (add w (opposite p)))))
            (Q.≤-trans (Q.+-mono-≤ (one-side r ir h B (Q.<⇒≤ ph) p bp)
              (one-side r ir h B (Q.<⇒≤ ph) (opposite p)
                (Q.≤-trans (Q.≤-reflexive (radius-even p)) bp))) cap))))

  reflect : ∀ v B η e e′ → Straight (opposite v) B η e e′ → Straight v B η (opposite e) (opposite e′)
  reflect v B η e e′ path p bp = begin
    dist (opposite e) p + norm v + dist (add p v) (opposite e′)
      ≡⟨ cong₂ _+_ (cong₂ _+_ (mirror e p) (sym (even v))) (mirror′ (add p v) e′) ⟩
    dist e (opposite p) + norm (opposite v) + dist (opposite (add p v)) e′
      ≡⟨ cong (λ z → dist e (opposite p) + norm (opposite v) + dist z e′) (neg-add p v) ⟩
    dist e (opposite p) + norm (opposite v) + dist (add (opposite p) (opposite v)) e′
      ≤⟨ path (opposite p) (Q.≤-trans (Q.≤-reflexive (radius-even p)) bp) ⟩
    dist e e′ + η
      ≡⟨ cong (_+ η) (sym (dist-even e e′)) ⟩
    dist (opposite e) (opposite e′) + η ∎
    where
    neg-add : ∀ p v → opposite (add p v) ≡ add (opposite p) (opposite v)
    neg-add (x , y) (a , b) = cong₂ _,_ (Q.neg-distrib-+ x a) (Q.neg-distrib-+ y b)
    nn : ∀ x → x ≡ - (- x)
    nn = solve-∀
    inv : ∀ p → p ≡ opposite (opposite p)
    inv (x , y) = cong₂ _,_ (nn x) (nn y)
    mirror : ∀ a b → dist (opposite a) b ≡ dist a (opposite b)
    mirror a b = trans (cong (dist (opposite a)) (inv b)) (dist-even a (opposite b))
    mirror′ : ∀ a b → dist a (opposite b) ≡ dist (opposite a) b
    mirror′ a b = sym (mirror a b)

nearly-straight : ∀ v B η → 0ℚ ≤ B → 0ℚ < η →
  ∃ λ e → ∃ λ e′ → Straight v B η e e′
nearly-straight (x , y) B η nb pe with Q.≤-total 0ℚ y
... | inj₁ nn = northward x y nn B η nb pe
... | inj₂ np = use (northward (- x) (- y) (Q.neg-antimono-≤ np) B η nb pe)
  where
  use : (∃ λ e → ∃ λ e′ → Straight (- x , - y) B η e e′) →
    ∃ λ e → ∃ λ e′ → Straight (x , y) B η e e′
  use (e , e′ , path) = opposite e , opposite e′ , reflect (x , y) B η e e′ path
