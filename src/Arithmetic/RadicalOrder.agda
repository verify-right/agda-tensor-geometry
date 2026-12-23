{-# OPTIONS --safe --without-K #-}
-- The real order on ℚ[√d] = {a + b√d}, decided by rational comparisons.
--
-- For a rational d > 0 that is not a square (`irr`), the element
-- x = (a , b) ↦ a + b√d is nonnegative iff
--
--   T1 x :  0 ≤ a  and  d b² ≤ a²      (a dominates), or
--   T2 x :  0 ≤ b  and  a² ≤ d b²      (b√d dominates).
--
-- (Sign cases: a, b ≥ 0 gives the larger square; a ≥ 0 > b needs a² ≥ d b²;
-- a < 0 ≤ b needs d b² ≥ a²; a, b < 0 is negative.) The cone NN is closed
-- under + and ×, total (NN x or NN (−x)), and NN x, NN (−x) force x = 0.
-- Hence the relation x ≤ y := NN (y − x) is a total order compatible with
-- + and with multiplication by nonnegatives, and `sqrt-monotone` holds:
-- 0 ≤ x, 0 ≤ y, x² ≤ y² imply x ≤ y.
--
-- Scripts: scripts/c2/check_radical_order.py compares the table with
-- floating-point signs and tests closure and monotonicity.
module Arithmetic.RadicalOrder where

open import Arithmetic.EuclidLength using (sqrt-monotone)
open import Arithmetic.RationalSquareOrder
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Data.Rational.Base using (ℚ; 0ℚ; 1ℚ; _+_; _*_; -_; _≤_; _<_; Positive; positive; NonNegative; nonNegative)
import Data.Rational.Properties as Q
open import Data.Rational.Tactic.RingSolver using (solve-∀)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Relation.Binary.Definitions using (tri<; tri≈; tri>)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst)

module Order (d : ℚ) (0<d : 0ℚ < d)
  (irr : ∀ a b → a * a ≡ d * (b * b) → a ≡ 0ℚ × b ≡ 0ℚ) where

  R : Set
  R = ℚ × ℚ

  infixl 6 _⊕_
  infixl 7 _⊗_
  _⊕_ : R → R → R
  (a , b) ⊕ (c , e) = a + c , b + e

  ⊖_ : R → R
  ⊖ (a , b) = - a , - b

  _⊗_ : R → R → R
  (a , b) ⊗ (c , e) = a * c + d * (b * e) , a * e + b * c

  emb : ℚ → R
  emb q = q , 0ℚ

  zeroR : R
  zeroR = 0ℚ , 0ℚ

  -- The two sign cases of a + b√d ≥ 0.
  T1 T2 NN : R → Set
  T1 (a , b) = 0ℚ ≤ a × d * (b * b) ≤ a * a
  T2 (a , b) = 0ℚ ≤ b × a * a ≤ d * (b * b)
  NN x = T1 x ⊎ T2 x

  private
    0≤d : 0ℚ ≤ d
    0≤d = Q.<⇒≤ 0<d

    d-mono : ∀ {p q} → p ≤ q → d * p ≤ d * q
    d-mono = Q.*-monoˡ-≤-nonNeg d {{nn 0≤d}}

    d≥0* : ∀ {p} → 0ℚ ≤ p → 0ℚ ≤ d * p
    d≥0* = mul⁺ 0≤d

    split : ∀ q → 0ℚ ≤ q ⊎ q < 0ℚ
    split q with Q.<-cmp 0ℚ q
    ... | tri< 0<q _ _ = inj₁ (Q.<⇒≤ 0<q)
    ... | tri≈ _ refl _ = inj₁ Q.≤-refl
    ... | tri> _ _ q<0 = inj₂ q<0

    -- X² ≤ W² and 0 ≤ W give X ≤ W.
    sq-bound : ∀ {X W} → 0ℚ ≤ W → X * X ≤ W * W → X ≤ W
    sq-bound {X} {W} 0≤W h with Q.≤-total X 0ℚ
    ... | inj₁ X≤0 = Q.≤-trans X≤0 0≤W
    ... | inj₂ 0≤X = sqrt-monotone 0≤X 0≤W h

    -- (a, b) with a, b ≥ 0 is nonnegative.
    pp-NN : ∀ {f g} → 0ℚ ≤ f → 0ℚ ≤ g → NN (f , g)
    pp-NN {f} {g} 0≤f 0≤g with Q.≤-total (d * (g * g)) (f * f)
    ... | inj₁ h = inj₁ (0≤f , h)
    ... | inj₂ h = inj₂ (0≤g , h)

    expand : ∀ d b e → d * ((b + e) * (b + e)) ≡ d * (b * b) + d * (e * e) + (d * (b * e) + d * (b * e))
    expand = solve-∀

    expand₂ : ∀ a c → (a + c) * (a + c) ≡ a * a + c * c + (a * c + a * c)
    expand₂ = solve-∀

    -- d b e ≤ a c when d b² ≤ a², d e² ≤ c².
    cross₁ : ∀ {a b c e} → 0ℚ ≤ a → 0ℚ ≤ c → d * (b * b) ≤ a * a → d * (e * e) ≤ c * c →
      d * (b * e) ≤ a * c
    cross₁ {a} {b} {c} {e} 0≤a 0≤c hb he = sq-bound (mul⁺ 0≤a 0≤c)
      (Q.≤-trans (Q.≤-reflexive (sq₁ d b e))
        (Q.≤-trans (mul-mono (d≥0* (square≥0 b)) (d≥0* (square≥0 e)) hb he)
          (Q.≤-reflexive (sym (sq₂ a c)))))
      where
      sq₁ : ∀ d b e → d * (b * e) * (d * (b * e)) ≡ d * (b * b) * (d * (e * e))
      sq₁ = solve-∀
      sq₂ : ∀ a c → a * c * (a * c) ≡ a * a * (c * c)
      sq₂ = solve-∀

    -- a c ≤ d b e when a² ≤ d b², c² ≤ d e², 0 ≤ b, 0 ≤ e.
    cross₂ : ∀ {a b c e} → 0ℚ ≤ b → 0ℚ ≤ e → a * a ≤ d * (b * b) → c * c ≤ d * (e * e) →
      a * c ≤ d * (b * e)
    cross₂ {a} {b} {c} {e} 0≤b 0≤e ha hc = sq-bound (d≥0* (mul⁺ 0≤b 0≤e))
      (Q.≤-trans (Q.≤-reflexive (sq₂ a c))
        (Q.≤-trans (mul-mono (square≥0 a) (square≥0 c) ha hc)
          (Q.≤-reflexive (sym (sq₁ d b e)))))
      where
      sq₁ : ∀ d b e → d * (b * e) * (d * (b * e)) ≡ d * (b * b) * (d * (e * e))
      sq₁ = solve-∀
      sq₂ : ∀ a c → a * c * (a * c) ≡ a * a * (c * c)
      sq₂ = solve-∀

    le-add-r : ∀ {p q} → 0ℚ ≤ q → p ≤ p + q
    le-add-r {p} h = Q.≤-trans (Q.≤-reflexive (sym (Q.+-identityʳ p))) (Q.+-monoʳ-≤ p h)

    le-add-l : ∀ {p q} → 0ℚ ≤ p → q ≤ p + q
    le-add-l {p} {q} h = Q.≤-trans (Q.≤-reflexive (sym (Q.+-identityˡ q))) (Q.+-monoˡ-≤ q h)

    neg≥0 : ∀ {q} → q < 0ℚ → 0ℚ ≤ - q
    neg≥0 h = Q.neg-antimono-≤ (Q.<⇒≤ h)

    -- p + q < 0 gives p < −q.
    lt-neg : ∀ {p q} → p + q < 0ℚ → p < - q
    lt-neg {p} {q} h = Q.≤-<-trans (Q.≤-reflexive (back p q))
      (Q.<-≤-trans (Q.+-monoˡ-< (- q) h) (Q.≤-reflexive (Q.+-identityˡ (- q))))
      where
      back : ∀ p q → p ≡ p + q + - q
      back = solve-∀

  add-11 : ∀ {a b c e} → T1 (a , b) → T1 (c , e) → T1 (a + c , b + e)
  add-11 {a} {b} {c} {e} (0≤a , hb) (0≤c , he) = add⁺ 0≤a 0≤c ,
    Q.≤-trans (Q.≤-reflexive (expand d b e))
      (Q.≤-trans (Q.+-mono-≤ (Q.+-mono-≤ hb he)
                   (Q.+-mono-≤ (cross₁ {a} {b} {c} {e} 0≤a 0≤c hb he) (cross₁ {a} {b} {c} {e} 0≤a 0≤c hb he)))
        (Q.≤-reflexive (sym (expand₂ a c))))

  add-22 : ∀ {a b c e} → T2 (a , b) → T2 (c , e) → T2 (a + c , b + e)
  add-22 {a} {b} {c} {e} (0≤b , ha) (0≤e , hc) = add⁺ 0≤b 0≤e ,
    Q.≤-trans (Q.≤-reflexive (expand₂ a c))
      (Q.≤-trans (Q.+-mono-≤ (Q.+-mono-≤ ha hc)
                   (Q.+-mono-≤ (cross₂ {a} {b} {c} {e} 0≤b 0≤e ha hc) (cross₂ {a} {b} {c} {e} 0≤b 0≤e ha hc)))
        (Q.≤-reflexive (sym (expand d b e))))

  private
    -- a + c < 0 and b + e < 0 are impossible for x ∈ T1, y ∈ T2.
    both-neg : ∀ {a b c e} → T1 (a , b) → T2 (c , e) → b < 0ℚ → c < 0ℚ →
      a + c < 0ℚ → b + e < 0ℚ → ⊥
    both-neg {a} {b} {c} {e} (0≤a , hb) (0≤e , hc) b<0 c<0 f<0 g<0 =
      Q.<-irrefl refl (Q.≤-<-trans hc
        (Q.<-trans (Q.<-≤-trans d-lt hb) a<c))
      where
      a<c : a * a < c * c
      a<c = Q.<-≤-trans (sq-lt 0≤a (lt-neg f<0)) (Q.≤-reflexive (sq-neg c))
      e<b : e * e < b * b
      e<b = Q.<-≤-trans (sq-lt 0≤e (lt-neg {e} {b} (Q.<-≤-trans (Q.≤-<-trans (Q.≤-reflexive (Q.+-comm e b)) g<0) Q.≤-refl)))
              (Q.≤-reflexive (sq-neg b))
      d-lt : d * (e * e) < d * (b * b)
      d-lt = Q.*-monoʳ-<-pos d {{positive 0<d}} e<b

    h1sq₁ : ∀ a c → (a + c) * (- c) * ((a + c) * (- c)) ≡ (a + c) * (a + c) * (c * c)
    h1sq₁ = solve-∀
    h1sq₂ : ∀ d b e → d * ((b + e) * (b + e)) * (d * (e * e)) ≡ d * (- (b + e) * e) * (d * (- (b + e) * e))
    h1sq₂ = solve-∀
    h1id₁ : ∀ a c → a * a ≡ (a + c) * (a + c) + c * c + ((a + c) * (- c) + (a + c) * (- c))
    h1id₁ = solve-∀
    h1id₂ : ∀ d b e → d * ((b + e) * (b + e)) + d * (e * e) + (d * (- (b + e) * e) + d * (- (b + e) * e)) ≡ d * (b * b)
    h1id₂ = solve-∀

    -- a + c ≥ 0, b + e < 0 with f² < d g² is impossible.
    H1 : ∀ {a b c e} → T1 (a , b) → T2 (c , e) → c < 0ℚ → b + e < 0ℚ →
      (a + c) * (a + c) < d * ((b + e) * (b + e)) → ⊥
    H1 {a} {b} {c} {e} (0≤a , hb) (0≤e , hc) c<0 g<0 f2 = Q.<-irrefl refl (Q.<-≤-trans a2 hb)
      where
      0≤W : 0ℚ ≤ d * ((- (b + e)) * e)
      0≤W = d≥0* (mul⁺ (neg≥0 g<0) 0≤e)
      XW : (a + c) * (- c) ≤ d * ((- (b + e)) * e)
      XW = sq-bound 0≤W
        (Q.≤-trans (Q.≤-reflexive (h1sq₁ a c))
          (Q.≤-trans (mul-mono (square≥0 (a + c)) (square≥0 c) (Q.<⇒≤ f2) hc)
            (Q.≤-reflexive (h1sq₂ d b e))))
      a2 : a * a < d * (b * b)
      a2 = Q.<-≤-trans
        (Q.≤-<-trans (Q.≤-reflexive (h1id₁ a c))
          (Q.+-mono-<-≤ (Q.+-mono-<-≤ f2 hc) (Q.+-mono-≤ XW XW)))
        (Q.≤-reflexive (h1id₂ d b e))

    h2sq₁ : ∀ d b e → d * ((b + e) * (- b)) * (d * ((b + e) * (- b))) ≡ d * ((b + e) * (b + e)) * (d * (b * b))
    h2sq₁ = solve-∀
    h2sq₂ : ∀ a c → (- (a + c)) * a * ((- (a + c)) * a) ≡ (a + c) * (a + c) * (a * a)
    h2sq₂ = solve-∀
    h2id₁ : ∀ d b e → d * (e * e) ≡ d * ((b + e) * (b + e)) + d * (b * b) + (d * ((b + e) * (- b)) + d * ((b + e) * (- b)))
    h2id₁ = solve-∀
    h2id₂ : ∀ a c → (a + c) * (a + c) + a * a + ((- (a + c)) * a + (- (a + c)) * a) ≡ c * c
    h2id₂ = solve-∀

    -- a + c < 0 with d g² < f² is impossible for x ∈ T1, y ∈ T2.
    H2 : ∀ {a b c e} → T1 (a , b) → T2 (c , e) → a + c < 0ℚ →
      d * ((b + e) * (b + e)) < (a + c) * (a + c) → ⊥
    H2 {a} {b} {c} {e} (0≤a , hb) (0≤e , hc) f<0 g2 = Q.<-irrefl refl (Q.<-≤-trans lt hc)
      where
      XW : d * ((b + e) * (- b)) ≤ (- (a + c)) * a
      XW = sq-bound (mul⁺ (neg≥0 f<0) 0≤a)
        (Q.≤-trans (Q.≤-reflexive (h2sq₁ d b e))
          (Q.≤-trans (mul-mono (d≥0* (square≥0 (b + e))) (d≥0* (square≥0 b)) (Q.<⇒≤ g2) hb)
            (Q.≤-reflexive (sym (h2sq₂ a c)))))
      lt : d * (e * e) < c * c
      lt = Q.≤-<-trans (Q.≤-reflexive (h2id₁ d b e))
        (Q.<-≤-trans (Q.+-mono-<-≤ (Q.+-mono-<-≤ g2 hb) (Q.+-mono-≤ XW XW))
          (Q.≤-reflexive (h2id₂ a c)))

  add-12 : ∀ {a b c e} → T1 (a , b) → T2 (c , e) → NN (a + c , b + e)
  add-12 {a} {b} {c} {e} x@(0≤a , hb) y@(0≤e , hc) with split b | split c
  ... | inj₁ 0≤b | inj₁ 0≤c = pp-NN (add⁺ 0≤a 0≤c) (add⁺ 0≤b 0≤e)
  ... | inj₂ b<0 | inj₁ 0≤c with split (b + e)
  ...   | inj₁ 0≤g = pp-NN (add⁺ 0≤a 0≤c) 0≤g
  ...   | inj₂ g<0 = inj₁ (add⁺ 0≤a 0≤c ,
    Q.≤-trans (d-mono {(b + e) * (b + e)} {b * b} (sq-anti {b} {b + e} (Q.<⇒≤ g<0) (le-add-r {b} {e} 0≤e)))
      (Q.≤-trans hb (sq-le {a + c} {a} 0≤a (le-add-r {a} {c} 0≤c))))
  add-12 {a} {b} {c} {e} x@(0≤a , hb) y@(0≤e , hc) | inj₁ 0≤b | inj₂ c<0 with split (a + c)
  ... | inj₁ 0≤f = pp-NN 0≤f (add⁺ 0≤b 0≤e)
  ... | inj₂ f<0 = inj₂ (add⁺ 0≤b 0≤e ,
    Q.≤-trans (sq-anti {c} {a + c} (Q.<⇒≤ f<0) (le-add-l {a} {c} 0≤a))
      (Q.≤-trans hc (d-mono {e * e} {(b + e) * (b + e)} (sq-le {b + e} {e} 0≤e (le-add-l {b} {e} 0≤b)))))
  add-12 {a} {b} {c} {e} x@(0≤a , hb) y@(0≤e , hc) | inj₂ b<0 | inj₂ c<0 with split (a + c) | split (b + e)
  ... | inj₁ 0≤f | inj₁ 0≤g = pp-NN 0≤f 0≤g
  ... | inj₂ f<0 | inj₂ g<0 = ⊥-elim (both-neg {a} {b} {c} {e} x y b<0 c<0 f<0 g<0)
  ... | inj₁ 0≤f | inj₂ g<0 with Q.<-cmp ((a + c) * (a + c)) (d * ((b + e) * (b + e)))
  ...   | tri< f2 _ _ = ⊥-elim (H1 {a} {b} {c} {e} x y c<0 g<0 f2)
  ...   | tri≈ _ eq _ = inj₁ (0≤f , Q.≤-reflexive (sym eq))
  ...   | tri> _ _ g2 = inj₁ (0≤f , Q.<⇒≤ g2)
  add-12 {a} {b} {c} {e} x@(0≤a , hb) y@(0≤e , hc) | inj₂ b<0 | inj₂ c<0 | inj₂ f<0 | inj₁ 0≤g
    with Q.<-cmp (d * ((b + e) * (b + e))) ((a + c) * (a + c))
  ... | tri< g2 _ _ = ⊥-elim (H2 {a} {b} {c} {e} x y f<0 g2)
  ... | tri≈ _ eq _ = inj₂ (0≤g , Q.≤-reflexive (sym eq))
  ... | tri> _ _ f2 = inj₂ (0≤g , Q.<⇒≤ f2)

  add-NN : ∀ {x y} → NN x → NN y → NN (x ⊕ y)
  add-NN {a , b} {c , e} (inj₁ x) (inj₁ y) = inj₁ (add-11 {a} {b} {c} {e} x y)
  add-NN {a , b} {c , e} (inj₂ x) (inj₂ y) = inj₂ (add-22 {a} {b} {c} {e} x y)
  add-NN {a , b} {c , e} (inj₁ x) (inj₂ y) = add-12 {a} {b} {c} {e} x y
  add-NN {a , b} {c , e} (inj₂ x) (inj₁ y) =
    subst NN (cong₂ _,_ (Q.+-comm c a) (Q.+-comm e b)) (add-12 {c} {e} {a} {b} y x)
