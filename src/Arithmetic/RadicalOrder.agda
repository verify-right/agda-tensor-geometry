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
open import Relation.Nullary using (yes; no)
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

  -- Multiplication by √d: σ (p , q) = (d q , p). It is additive, maps the
  -- cone into itself and swaps the sign cases T1 and T2.
  σ : R → R
  σ (p , q) = d * q , p

  private
    d-cancel : ∀ {p q} → d * p ≤ d * q → p ≤ q
    d-cancel = Q.*-cancelˡ-≤-pos d {{positive 0<d}}

    sub-nonneg : ∀ {p q} → p ≤ q → 0ℚ ≤ q + - p
    sub-nonneg {p} {q} h = Q.≤-trans (Q.≤-reflexive (sym (Q.+-inverseʳ p))) (Q.+-monoˡ-≤ (- p) h)

    nonneg-sub : ∀ {p q} → 0ℚ ≤ q + - p → p ≤ q
    nonneg-sub {p} {q} h = Q.≤-trans (Q.≤-reflexive (sym (Q.+-identityˡ p)))
      (Q.≤-trans (Q.+-monoˡ-≤ p h) (Q.≤-reflexive (back p q)))
      where
      back : ∀ p q → q + - p + p ≡ q
      back = solve-∀

    mulT1-id : ∀ d a b c e → (a * c + d * (b * e)) * (a * c + d * (b * e))
      ≡ d * ((a * e + b * c) * (a * e + b * c)) + (a * a + - (d * (b * b))) * (c * c + - (d * (e * e)))
    mulT1-id = solve-∀

    mulT1-first : ∀ d a b c e → a * c + d * (b * e) ≡ a * c + - (d * ((- b) * e))
    mulT1-first = solve-∀

  mul-11 : ∀ {a b c e} → T1 (a , b) → T1 (c , e) → T1 ((a , b) ⊗ (c , e))
  mul-11 {a} {b} {c} {e} (0≤a , hb) (0≤c , he) = first , second
    where
    ac≥ : d * ((- b) * e) ≤ a * c
    ac≥ = cross₁ {a} {(- b)} {c} {e} 0≤a 0≤c (Q.≤-trans (Q.≤-reflexive (cong (d *_) (sq-neg b))) hb) he
    first : 0ℚ ≤ a * c + d * (b * e)
    first = Q.≤-trans (sub-nonneg ac≥) (Q.≤-reflexive (sym (mulT1-first d a b c e)))
    N : 0ℚ ≤ (a * a + - (d * (b * b))) * (c * c + - (d * (e * e)))
    N = mul⁺ (sub-nonneg hb) (sub-nonneg he)
    second : d * ((a * e + b * c) * (a * e + b * c)) ≤ (a * c + d * (b * e)) * (a * c + d * (b * e))
    second = Q.≤-trans (le-add-r {d * ((a * e + b * c) * (a * e + b * c))} N)
      (Q.≤-reflexive (sym (mulT1-id d a b c e)))

  private
    σσ-id : ∀ d q → d * q * (d * q) ≡ d * (d * (q * q))
    σσ-id = solve-∀

    σ-reflect : ∀ {p q} → NN (σ (p , q)) → NN (p , q)
    σ-reflect {p} {q} (inj₁ (0≤dq , h)) = inj₂
      (d-cancel (Q.≤-trans (Q.≤-reflexive (Q.*-zeroʳ d)) 0≤dq) ,
       d-cancel (Q.≤-trans h (Q.≤-reflexive (σσ-id d q))))
    σ-reflect {p} {q} (inj₂ (0≤p , h)) = inj₁ (0≤p ,
      d-cancel (Q.≤-trans (Q.≤-reflexive (sym (σσ-id d q))) h))

    -- y ∈ T2 gives σ y ∈ T1.
    σ-T2 : ∀ {c e} → T2 (c , e) → T1 (σ (c , e))
    σ-T2 {c} {e} (0≤e , h) = d≥0* 0≤e ,
      Q.≤-trans (d-mono h) (Q.≤-reflexive (sym (σσ-id d e)))

    σ-⊗ˡ : ∀ x y → σ x ⊗ y ≡ σ (x ⊗ y)
    σ-⊗ˡ (a , b) (c , e) = cong₂ _,_ (solve-∀' d a b c e) (solve-∀'' d a b c e)
      where
      solve-∀' : ∀ d a b c e → d * b * c + d * (a * e) ≡ d * (a * e + b * c)
      solve-∀' = solve-∀
      solve-∀'' : ∀ d a b c e → d * b * e + a * c ≡ a * c + d * (b * e)
      solve-∀'' = solve-∀

    ⊗-comm : ∀ x y → x ⊗ y ≡ y ⊗ x
    ⊗-comm (a , b) (c , e) = cong₂ _,_ (c₁ d a b c e) (c₂ a b c e)
      where
      c₁ : ∀ d a b c e → a * c + d * (b * e) ≡ c * a + d * (e * b)
      c₁ = solve-∀
      c₂ : ∀ a b c e → a * e + b * c ≡ c * b + e * a
      c₂ = solve-∀

    σ-⊗ʳ : ∀ x y → x ⊗ σ y ≡ σ (x ⊗ y)
    σ-⊗ʳ x y = trans (⊗-comm x (σ y)) (trans (σ-⊗ˡ y x) (cong σ (⊗-comm y x)))

  mul-NN : ∀ {x y} → NN x → NN y → NN (x ⊗ y)
  mul-NN {a , b} {c , e} (inj₁ x) (inj₁ y) = inj₁ (mul-11 {a} {b} {c} {e} x y)
  mul-NN {x} {y} (inj₁ x₁) (inj₂ y₂) = σ-reflect {proj₁ (x ⊗ y)} {proj₂ (x ⊗ y)}
    (subst NN (σ-⊗ʳ x y) (inj₁ (mul-11 {proj₁ x} {proj₂ x} {proj₁ (σ y)} {proj₂ (σ y)} x₁ (σ-T2 {proj₁ y} {proj₂ y} y₂))))
  mul-NN {x} {y} (inj₂ x₂) (inj₁ y₁) = σ-reflect {proj₁ (x ⊗ y)} {proj₂ (x ⊗ y)}
    (subst NN (σ-⊗ˡ x y) (inj₁ (mul-11 {proj₁ (σ x)} {proj₂ (σ x)} {proj₁ y} {proj₂ y} (σ-T2 {proj₁ x} {proj₂ x} x₂) y₁)))
  mul-NN {x} {y} (inj₂ x₂) (inj₂ y₂) = σ-reflect {proj₁ (x ⊗ y)} {proj₂ (x ⊗ y)}
    (σ-reflect {proj₁ (σ (x ⊗ y))} {proj₂ (σ (x ⊗ y))}
      (subst NN (trans (σ-⊗ʳ (σ x) y) (cong σ (σ-⊗ˡ x y)))
        (inj₁ (mul-11 {proj₁ (σ x)} {proj₂ (σ x)} {proj₁ (σ y)} {proj₂ (σ y)}
                 (σ-T2 {proj₁ x} {proj₂ x} x₂) (σ-T2 {proj₁ y} {proj₂ y} y₂)))))

  zero-NN : NN zeroR
  zero-NN = inj₁ (Q.≤-refl , Q.≤-reflexive (trans (Q.*-zeroʳ d) refl))

  -- Totality of the sign.
  total-NN : ∀ x → NN x ⊎ NN (⊖ x)
  total-NN (p , q) with Q.≤-total (d * (q * q)) (p * p)
  ... | inj₁ h with split p
  ...   | inj₁ 0≤p = inj₁ (inj₁ (0≤p , h))
  ...   | inj₂ p<0 = inj₂ (inj₁ (neg≥0 p<0 ,
    Q.≤-trans (Q.≤-reflexive (cong (d *_) (sq-neg q))) (Q.≤-trans h (Q.≤-reflexive (sym (sq-neg p))))))
  total-NN (p , q) | inj₂ h with split q
  ... | inj₁ 0≤q = inj₁ (inj₂ (0≤q , h))
  ... | inj₂ q<0 = inj₂ (inj₂ (neg≥0 q<0 ,
    Q.≤-trans (Q.≤-reflexive (sq-neg p)) (Q.≤-trans h (Q.≤-reflexive (cong (d *_) (sym (sq-neg q)))))))

  private
    ≤0 : ∀ {p} → 0ℚ ≤ - p → p ≤ 0ℚ
    ≤0 {p} h = Q.≤-trans (Q.≤-reflexive (sym (negneg p))) (Q.neg-antimono-≤ h)
      where
      negneg : ∀ p → - (- p) ≡ p
      negneg = solve-∀

    zero-from : ∀ {p} → 0ℚ ≤ p → 0ℚ ≤ - p → p ≡ 0ℚ
    zero-from h k = Q.≤-antisym (≤0 k) h

    -- p² = d q² gives p = q = 0 (irr); package it.
    via-irr : ∀ {p q} → p * p ≡ d * (q * q) → (p , q) ≡ zeroR
    via-irr {p} {q} eq with irr p q eq
    ... | refl , refl = refl

  -- A nonnegative element whose negative is nonnegative is zero.
  antisym-NN : ∀ {x} → NN x → NN (⊖ x) → x ≡ zeroR
  antisym-NN {p , q} (inj₁ (0≤p , h)) (inj₁ (0≤-p , _)) = via-irr (T1T1 (zero-from 0≤p 0≤-p) h)
    where
    T1T1 : p ≡ 0ℚ → d * (q * q) ≤ p * p → p * p ≡ d * (q * q)
    T1T1 refl h = trans (Q.*-zeroˡ 0ℚ) (sym (Q.≤-antisym (Q.≤-trans h (Q.≤-reflexive (Q.*-zeroˡ 0ℚ))) (d≥0* (square≥0 q))))
  antisym-NN {p , q} (inj₁ (_ , h)) (inj₂ (_ , k)) = via-irr
    (Q.≤-antisym (Q.≤-trans (Q.≤-reflexive (sym (sq-neg p))) (Q.≤-trans k (Q.≤-reflexive (cong (d *_) (sq-neg q))))) h)
  antisym-NN {p , q} (inj₂ (_ , h)) (inj₁ (_ , k)) = via-irr
    (Q.≤-antisym h (Q.≤-trans (Q.≤-reflexive (sym (cong (d *_) (sq-neg q)))) (Q.≤-trans k (Q.≤-reflexive (sq-neg p)))))
  antisym-NN {p , q} (inj₂ (0≤q , h)) (inj₂ (0≤-q , _)) = via-irr (T2T2 (zero-from 0≤q 0≤-q) h)
    where
    T2T2 : q ≡ 0ℚ → p * p ≤ d * (q * q) → p * p ≡ d * (q * q)
    T2T2 refl h = Q.≤-antisym h (Q.≤-trans (Q.≤-reflexive (Q.*-zeroʳ d)) (square≥0 p))

  private
    sub-zero : ∀ {p q} → p + - q ≡ 0ℚ → p ≡ q
    sub-zero {p} {q} h = trans (back p q) (trans (cong (_+ q) h) (Q.+-identityˡ q))
      where
      back : ∀ p q → p ≡ p + - q + q
      back = solve-∀

    pN-id : ∀ d p q r s → p * (r * r + - (d * (s * s))) ≡ r * (p * r + d * (q * s)) + - (d * s * (p * s + q * r))
    pN-id = solve-∀
    qN-id : ∀ d p q r s → q * (r * r + - (d * (s * s))) ≡ r * (p * s + q * r) + - (s * (p * r + d * (q * s)))
    qN-id = solve-∀
    zero-pN : ∀ d r s → r * 0ℚ + - (d * s * 0ℚ) ≡ 0ℚ
    zero-pN = solve-∀
    zero-qN : ∀ r s → r * 0ℚ + - (s * 0ℚ) ≡ 0ℚ
    zero-qN = solve-∀

    pN : ∀ p q r s → (p , q) ⊗ (r , s) ≡ zeroR → p * (r * r + - (d * (s * s))) ≡ 0ℚ
    pN p q r s eq = trans (pN-id d p q r s)
      (trans (cong₂ (λ u v → r * u + - (d * s * v)) (cong proj₁ eq) (cong proj₂ eq)) (zero-pN d r s))
    qN : ∀ p q r s → (p , q) ⊗ (r , s) ≡ zeroR → q * (r * r + - (d * (s * s))) ≡ 0ℚ
    qN p q r s eq = trans (qN-id d p q r s)
      (trans (cong₂ (λ u v → r * v + - (s * u)) (cong proj₁ eq) (cong proj₂ eq)) (zero-qN r s))

  private
    dom-core : ∀ {p q r s} (N : ℚ) → N ≡ r * r + - (d * (s * s)) → p * N ≡ 0ℚ → q * N ≡ 0ℚ →
      (p , q) ≡ zeroR ⊎ (r , s) ≡ zeroR
    dom-core {p} {q} {r} {s} N N≡ pN0 qN0 with Q._≟_ N 0ℚ
    ... | yes N0 = inj₂ (via-irr (sub-zero (trans (sym N≡) N0)))
    ... | no N≢0 = inj₁ (cong₂ _,_ (kill (Q.p*q≡0⇒p≡0∨q≡0 {p} {N} pN0)) (kill (Q.p*q≡0⇒p≡0∨q≡0 {q} {N} qN0)))
      where
      kill : ∀ {t} → t ≡ 0ℚ ⊎ N ≡ 0ℚ → t ≡ 0ℚ
      kill (inj₁ t0) = t0
      kill (inj₂ N0) = ⊥-elim (N≢0 N0)

  -- ℚ[√d] has no zero divisors (d is not a square).
  domain : ∀ {u v} → u ⊗ v ≡ zeroR → u ≡ zeroR ⊎ v ≡ zeroR
  domain {p , q} {r , s} eq = dom-core {p} {q} {r} {s} (r * r + - (d * (s * s))) refl (pN p q r s eq) (qN p q r s eq)

  ------------------------------------------------------------------
  -- The order x ≤ y := NN (y − x)

  infix 4 _≤R_
  _≤R_ : R → R → Set
  x ≤R y = NN (y ⊕ ⊖ x)

  private
    R≡ : ∀ {p q p' q' : ℚ} → p ≡ p' → q ≡ q' → (p , q) ≡ (p' , q')
    R≡ refl refl = refl

  ⊕-assoc : ∀ x y z → (x ⊕ y) ⊕ z ≡ x ⊕ (y ⊕ z)
  ⊕-assoc (a , b) (c , e) (f , g) = R≡ (Q.+-assoc a c f) (Q.+-assoc b e g)

  ⊕-comm : ∀ x y → x ⊕ y ≡ y ⊕ x
  ⊕-comm (a , b) (c , e) = R≡ (Q.+-comm a c) (Q.+-comm b e)

  ⊕-identityˡ : ∀ x → zeroR ⊕ x ≡ x
  ⊕-identityˡ (a , b) = R≡ (Q.+-identityˡ a) (Q.+-identityˡ b)

  ⊕-inverseʳ : ∀ x → x ⊕ ⊖ x ≡ zeroR
  ⊕-inverseʳ (a , b) = R≡ (Q.+-inverseʳ a) (Q.+-inverseʳ b)

  private
    sub-trans : ∀ x y z → (z ⊕ ⊖ y) ⊕ (y ⊕ ⊖ x) ≡ z ⊕ ⊖ x
    sub-trans (a , b) (c , e) (f , g) = R≡ (s a c f) (s b e g)
      where
      s : ∀ a c f → (f + - c) + (c + - a) ≡ f + - a
      s = solve-∀

    sub-mono : ∀ x y u v → (y ⊕ ⊖ x) ⊕ (v ⊕ ⊖ u) ≡ (y ⊕ v) ⊕ ⊖ (x ⊕ u)
    sub-mono (a , b) (c , e) (f , g) (h , i) = R≡ (s a c f h) (s b e g i)
      where
      s : ∀ a c f h → (c + - a) + (h + - f) ≡ (c + h) + - (a + f)
      s = solve-∀

    sub-flip : ∀ x y → x ⊕ ⊖ y ≡ ⊖ (y ⊕ ⊖ x)
    sub-flip (a , b) (c , e) = R≡ (s a c) (s b e)
      where
      s : ∀ a c → a + - c ≡ - (c + - a)
      s = solve-∀

    sub-zero-R : ∀ {x y} → y ⊕ ⊖ x ≡ zeroR → x ≡ y
    sub-zero-R {a , b} {c , e} eq = R≡ (sym (sub-zero (cong proj₁ eq))) (sym (sub-zero (cong proj₂ eq)))

  ≤R-refl : ∀ {x} → x ≤R x
  ≤R-refl {x} = subst NN {zeroR} {x ⊕ ⊖ x} (sym (⊕-inverseʳ x)) zero-NN

  ≤R-reflexive : ∀ {x y} → x ≡ y → x ≤R y
  ≤R-reflexive {x} refl = ≤R-refl {x}

  ≤R-trans : ∀ {x y z} → x ≤R y → y ≤R z → x ≤R z
  ≤R-trans {x} {y} {z} h k = subst NN (sub-trans x y z) (add-NN k h)

  ≤R-antisym : ∀ {x y} → x ≤R y → y ≤R x → x ≡ y
  ≤R-antisym {x} {y} h k = sub-zero-R (antisym-NN h (subst NN (sub-flip x y) k))

  +-mono-≤R : ∀ {x y u v} → x ≤R y → u ≤R v → (x ⊕ u) ≤R (y ⊕ v)
  +-mono-≤R {x} {y} {u} {v} h k = subst NN (sub-mono x y u v) (add-NN h k)

  -- Totality of the order.
  ≤R-total : ∀ x y → x ≤R y ⊎ y ≤R x
  ≤R-total x y with total-NN (y ⊕ ⊖ x)
  ... | inj₁ h = inj₁ h
  ... | inj₂ k = inj₂ (subst NN (sym (sub-flip x y)) k)

  private
    diff-sq : ∀ x y → (x ⊕ ⊖ y) ⊗ (x ⊕ y) ≡ ⊖ (y ⊗ y ⊕ ⊖ (x ⊗ x))
    diff-sq (p , q) (r , s) = R≡ (s₁ d p q r s) (s₂ p q r s)
      where
      s₁ : ∀ d p q r s → (p + - r) * (p + r) + d * ((q + - s) * (q + s))
           ≡ - ((r * r + d * (s * s)) + - (p * p + d * (q * q)))
      s₁ = solve-∀
      s₂ : ∀ p q r s → (p + - r) * (q + s) + (q + - s) * (p + r)
           ≡ - ((r * s + s * r) + - (p * q + q * p))
      s₂ = solve-∀

    plus-zero : ∀ x y → x ⊕ y ≡ zeroR → y ≡ ⊖ x
    plus-zero (p , q) (r , s) eq = R≡ (back p r (cong proj₁ eq)) (back q s (cong proj₂ eq))
      where
      back : ∀ p r → p + r ≡ 0ℚ → r ≡ - p
      back p r h = trans (b p r) (trans (cong (_+ - p) h) (Q.+-identityˡ (- p)))
        where
        b : ∀ p r → r ≡ (p + r) + - p
        b = solve-∀

  private
    finish : ∀ {x y} → NN x → NN y → (x ⊕ ⊖ y ≡ zeroR) ⊎ (x ⊕ y ≡ zeroR) → NN (y ⊕ ⊖ x)
    finish {x} {y} nx ny (inj₁ x0) = subst NN (sym (trans (sub-flip y x) (cong ⊖_ x0))) zero-NN
    finish {x} {y} nx ny (inj₂ s0) = subst NN (sym (cong₂ _⊕_ y0 (cong ⊖_ x0'))) zero-NN
      where
      ey : y ≡ ⊖ x
      ey = plus-zero x y s0
      x0' : x ≡ zeroR
      x0' = antisym-NN nx (subst NN ey ny)
      y0 : y ≡ zeroR
      y0 = trans ey (cong ⊖_ x0')

    neg-case : ∀ {x y} → NN x → NN y → NN (y ⊗ y ⊕ ⊖ (x ⊗ x)) → NN (⊖ (y ⊕ ⊖ x)) → NN (y ⊕ ⊖ x)
    neg-case {x} {y} nx ny h k = finish nx ny (domain {x ⊕ ⊖ y} {x ⊕ y} prod0)
      where
      prod : NN (⊖ (y ⊗ y ⊕ ⊖ (x ⊗ x)))
      prod = subst NN (diff-sq x y) (mul-NN (subst NN (sym (sub-flip x y)) k) (add-NN nx ny))
      D0 : y ⊗ y ⊕ ⊖ (x ⊗ x) ≡ zeroR
      D0 = antisym-NN h prod
      prod0 : (x ⊕ ⊖ y) ⊗ (x ⊕ y) ≡ zeroR
      prod0 = trans (diff-sq x y) (cong ⊖_ D0)

  -- sqrt-monotone: 0 ≤ x, 0 ≤ y, x² ≤ y² imply x ≤ y.
  sqrt-monotone-R : ∀ {x y} → NN x → NN y → NN (y ⊗ y ⊕ ⊖ (x ⊗ x)) → NN (y ⊕ ⊖ x)
  sqrt-monotone-R {x} {y} nx ny h = go (total-NN (y ⊕ ⊖ x))
    where
    go : NN (y ⊕ ⊖ x) ⊎ NN (⊖ (y ⊕ ⊖ x)) → NN (y ⊕ ⊖ x)
    go (inj₁ ok) = ok
    go (inj₂ k) = neg-case nx ny h k

  ------------------------------------------------------------------
  -- Rational elements

  private
    d0 : d * (0ℚ * 0ℚ) ≡ 0ℚ
    d0 = Q.*-zeroʳ d

  emb-NN : ∀ {r} → 0ℚ ≤ r → NN (emb r)
  emb-NN {r} 0≤r = inj₁ (0≤r , Q.≤-trans (Q.≤-reflexive d0) (square≥0 r))

  emb-⊕ : ∀ p q → emb p ⊕ emb q ≡ emb (p + q)
  emb-⊕ p q = refl

  emb-⊖ : ∀ p → ⊖ emb p ≡ emb (- p)
  emb-⊖ p = refl

  emb-⊗ : ∀ p q → emb p ⊗ emb q ≡ emb (p * q)
  emb-⊗ p q = cong₂ _,_ (trans (cong (p * q +_) d0) (Q.+-identityʳ (p * q)))
                        (trans (cong₂ _+_ (Q.*-zeroʳ p) (Q.*-zeroˡ q)) refl)

  emb-≤ : ∀ {p q} → p ≤ q → emb p ≤R emb q
  emb-≤ h = emb-NN (sub-nonneg h)

  -- Cancellation facts used by clients.
  diff-zero : ∀ {x y} → y ⊕ ⊖ x ≡ zeroR → x ≡ y
  diff-zero = sub-zero-R

  sum-zero : ∀ x y → x ⊕ y ≡ zeroR → y ≡ ⊖ x
  sum-zero = plus-zero
