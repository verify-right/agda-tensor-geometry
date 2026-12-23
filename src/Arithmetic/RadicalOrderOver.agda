{-# OPTIONS --safe --without-K #-}
-- The real order on Carrier[√d] = {a + b√d}, decided by rational comparisons.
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
module Arithmetic.RadicalOrderOver where

open import Arithmetic.OrderedDomain using (OrderedDomain; module Lemmas)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Integer.Base using (+_)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Relation.Binary.Definitions using (tri<; tri≈; tri>)
open import Relation.Nullary using (yes; no; Dec)
open import Relation.Nullary.Decidable using (_×?_; _⊎?_)
open import Data.Product.Properties using (≡-dec)
open import Algebra.Structures using (IsCommutativeRing)
open import Relation.Binary.Structures using (IsDecTotalOrder)
import Relation.Binary.PropositionalEquality as PE
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong; cong₂; subst)

module Order (K : OrderedDomain) where
 open OrderedDomain K using (Carrier; _+_; _*_; -_; 0#; 1#; _≤_; +-mono-≤; mul⁺; no-zero-divisors; isCommutativeRing)
 open Lemmas K
 open S using (solve; _:+_; _:*_; :-_; _:=_; con)
 module Ext (d : Carrier) (0<d : 0# < d)
  (irr : ∀ a b → a * a ≡ d * (b * b) → a ≡ 0# × b ≡ 0#) where
  R : Set
  R = Carrier × Carrier

  infixl 6 _⊕_
  infixl 7 _⊗_
  _⊕_ : R → R → R
  (a , b) ⊕ (c , e) = a + c , b + e

  ⊖_ : R → R
  ⊖ (a , b) = - a , - b

  _⊗_ : R → R → R
  (a , b) ⊗ (c , e) = a * c + d * (b * e) , a * e + b * c

  emb : Carrier → R
  emb q = q , 0#

  zeroR : R
  zeroR = 0# , 0#

  d00 : d * (0# * 0#) ≡ 0#
  d00 = trans (cong (d *_) (*-zeroˡ 0#)) (*-zeroʳ d)

  -- The two sign cases of a + b√d ≥ 0.
  T1 T2 NN : R → Set
  T1 (a , b) = 0# ≤ a × d * (b * b) ≤ a * a
  T2 (a , b) = 0# ≤ b × a * a ≤ d * (b * b)
  NN x = T1 x ⊎ T2 x

  private
    0≤d : 0# ≤ d
    0≤d = <⇒≤ 0<d

    d-mono : ∀ {p q} → p ≤ q → d * p ≤ d * q
    d-mono = *-monoˡ-≤-nonneg d 0≤d

    d≥0* : ∀ {p} → 0# ≤ p → 0# ≤ d * p
    d≥0* = mul⁺ 0≤d

    split : ∀ q → 0# ≤ q ⊎ q < 0#
    split q with <-cmp 0# q
    ... | tri< 0<q _ _ = inj₁ (<⇒≤ 0<q)
    ... | tri≈ _ refl _ = inj₁ ≤-refl
    ... | tri> _ _ q<0 = inj₂ q<0

    -- X² ≤ W² and 0 ≤ W give X ≤ W.
    sq-bound : ∀ {X W} → 0# ≤ W → X * X ≤ W * W → X ≤ W
    sq-bound {X} {W} 0≤W h with ≤-total X 0#
    ... | inj₁ X≤0 = ≤-trans X≤0 0≤W
    ... | inj₂ 0≤X = sqrt-monotone 0≤X 0≤W h

    -- (a, b) with a, b ≥ 0 is nonnegative.
    pp-NN : ∀ {f g} → 0# ≤ f → 0# ≤ g → NN (f , g)
    pp-NN {f} {g} 0≤f 0≤g with ≤-total (d * (g * g)) (f * f)
    ... | inj₁ h = inj₁ (0≤f , h)
    ... | inj₂ h = inj₂ (0≤g , h)

    expand : ∀ d b e → d * ((b + e) * (b + e)) ≡ d * (b * b) + d * (e * e) + (d * (b * e) + d * (b * e))
    expand = λ d b e → solve 3 (λ d b e → (d :* ((b :+ e) :* (b :+ e))) := (((d :* (b :* b)) :+ (d :* (e :* e))) :+ ((d :* (b :* e)) :+ (d :* (b :* e))))) refl d b e

    expand₂ : ∀ a c → (a + c) * (a + c) ≡ a * a + c * c + (a * c + a * c)
    expand₂ = λ a c → solve 2 (λ a c → ((a :+ c) :* (a :+ c)) := (((a :* a) :+ (c :* c)) :+ ((a :* c) :+ (a :* c)))) refl a c

    -- d b e ≤ a c when d b² ≤ a², d e² ≤ c².
    cross₁ : ∀ {a b c e} → 0# ≤ a → 0# ≤ c → d * (b * b) ≤ a * a → d * (e * e) ≤ c * c →
      d * (b * e) ≤ a * c
    cross₁ {a} {b} {c} {e} 0≤a 0≤c hb he = sq-bound (mul⁺ 0≤a 0≤c)
      (≤-trans (≤-reflexive (sq₁ d b e))
        (≤-trans (mul-mono (d≥0* (square≥0 b)) (d≥0* (square≥0 e)) hb he)
          (≤-reflexive (sym (sq₂ a c)))))
      where
      sq₁ : ∀ d b e → d * (b * e) * (d * (b * e)) ≡ d * (b * b) * (d * (e * e))
      sq₁ = λ d b e → solve 3 (λ d b e → ((d :* (b :* e)) :* (d :* (b :* e))) := ((d :* (b :* b)) :* (d :* (e :* e)))) refl d b e
      sq₂ : ∀ a c → a * c * (a * c) ≡ a * a * (c * c)
      sq₂ = λ a c → solve 2 (λ a c → ((a :* c) :* (a :* c)) := ((a :* a) :* (c :* c))) refl a c

    -- a c ≤ d b e when a² ≤ d b², c² ≤ d e², 0 ≤ b, 0 ≤ e.
    cross₂ : ∀ {a b c e} → 0# ≤ b → 0# ≤ e → a * a ≤ d * (b * b) → c * c ≤ d * (e * e) →
      a * c ≤ d * (b * e)
    cross₂ {a} {b} {c} {e} 0≤b 0≤e ha hc = sq-bound (d≥0* (mul⁺ 0≤b 0≤e))
      (≤-trans (≤-reflexive (sq₂ a c))
        (≤-trans (mul-mono (square≥0 a) (square≥0 c) ha hc)
          (≤-reflexive (sym (sq₁ d b e)))))
      where
      sq₁ : ∀ d b e → d * (b * e) * (d * (b * e)) ≡ d * (b * b) * (d * (e * e))
      sq₁ = λ d b e → solve 3 (λ d b e → ((d :* (b :* e)) :* (d :* (b :* e))) := ((d :* (b :* b)) :* (d :* (e :* e)))) refl d b e
      sq₂ : ∀ a c → a * c * (a * c) ≡ a * a * (c * c)
      sq₂ = λ a c → solve 2 (λ a c → ((a :* c) :* (a :* c)) := ((a :* a) :* (c :* c))) refl a c

    le-add-r : ∀ {p q} → 0# ≤ q → p ≤ p + q
    le-add-r {p} h = ≤-trans (≤-reflexive (sym (+-identityʳ p))) (+-monoʳ-≤ p h)

    le-add-l : ∀ {p q} → 0# ≤ p → q ≤ p + q
    le-add-l {p} {q} h = ≤-trans (≤-reflexive (sym (+-identityˡ q))) (+-monoˡ-≤ q h)

    neg≥0 : ∀ {q} → q < 0# → 0# ≤ - q
    neg≥0 h = neg-nonneg (<⇒≤ h)

    -- p + q < 0 gives p < −q.
    lt-neg : ∀ {p q} → p + q < 0# → p < - q
    lt-neg {p} {q} h = ≤-<-trans (≤-reflexive (back p q))
      (<-≤-trans (+-monoˡ-< (- q) h) (≤-reflexive (+-identityˡ (- q))))
      where
      back : ∀ p q → p ≡ p + q + - q
      back = λ p q → solve 2 (λ p q → p := ((p :+ q) :+ (:- q))) refl p q

  add-11 : ∀ {a b c e} → T1 (a , b) → T1 (c , e) → T1 (a + c , b + e)
  add-11 {a} {b} {c} {e} (0≤a , hb) (0≤c , he) = add⁺ 0≤a 0≤c ,
    ≤-trans (≤-reflexive (expand d b e))
      (≤-trans (+-mono-≤ (+-mono-≤ hb he)
                   (+-mono-≤ (cross₁ {a} {b} {c} {e} 0≤a 0≤c hb he) (cross₁ {a} {b} {c} {e} 0≤a 0≤c hb he)))
        (≤-reflexive (sym (expand₂ a c))))

  add-22 : ∀ {a b c e} → T2 (a , b) → T2 (c , e) → T2 (a + c , b + e)
  add-22 {a} {b} {c} {e} (0≤b , ha) (0≤e , hc) = add⁺ 0≤b 0≤e ,
    ≤-trans (≤-reflexive (expand₂ a c))
      (≤-trans (+-mono-≤ (+-mono-≤ ha hc)
                   (+-mono-≤ (cross₂ {a} {b} {c} {e} 0≤b 0≤e ha hc) (cross₂ {a} {b} {c} {e} 0≤b 0≤e ha hc)))
        (≤-reflexive (sym (expand d b e))))

  private
    -- a + c < 0 and b + e < 0 are impossible for x ∈ T1, y ∈ T2.
    both-neg : ∀ {a b c e} → T1 (a , b) → T2 (c , e) → b < 0# → c < 0# →
      a + c < 0# → b + e < 0# → ⊥
    both-neg {a} {b} {c} {e} (0≤a , hb) (0≤e , hc) b<0 c<0 f<0 g<0 =
      <-irrefl refl (≤-<-trans hc
        (<-trans (<-≤-trans d-lt hb) a<c))
      where
      a<c : a * a < c * c
      a<c = <-≤-trans (sq-lt 0≤a (lt-neg f<0)) (≤-reflexive (sq-neg c))
      e<b : e * e < b * b
      e<b = <-≤-trans (sq-lt 0≤e (lt-neg {e} {b} (<-≤-trans (≤-<-trans (≤-reflexive (+-comm e b)) g<0) ≤-refl)))
              (≤-reflexive (sq-neg b))
      d-lt : d * (e * e) < d * (b * b)
      d-lt = *-monoʳ-<-pos d 0<d e<b

    h1sq₁ : ∀ a c → (a + c) * (- c) * ((a + c) * (- c)) ≡ (a + c) * (a + c) * (c * c)
    h1sq₁ = λ a c → solve 2 (λ a c → (((a :+ c) :* (:- c)) :* ((a :+ c) :* (:- c))) := (((a :+ c) :* (a :+ c)) :* (c :* c))) refl a c
    h1sq₂ : ∀ d b e → d * ((b + e) * (b + e)) * (d * (e * e)) ≡ d * (- (b + e) * e) * (d * (- (b + e) * e))
    h1sq₂ = λ d b e → solve 3 (λ d b e → ((d :* ((b :+ e) :* (b :+ e))) :* (d :* (e :* e))) := ((d :* ((:- (b :+ e)) :* e)) :* (d :* ((:- (b :+ e)) :* e)))) refl d b e
    h1id₁ : ∀ a c → a * a ≡ (a + c) * (a + c) + c * c + ((a + c) * (- c) + (a + c) * (- c))
    h1id₁ = λ a c → solve 2 (λ a c → (a :* a) := ((((a :+ c) :* (a :+ c)) :+ (c :* c)) :+ (((a :+ c) :* (:- c)) :+ ((a :+ c) :* (:- c))))) refl a c
    h1id₂ : ∀ d b e → d * ((b + e) * (b + e)) + d * (e * e) + (d * (- (b + e) * e) + d * (- (b + e) * e)) ≡ d * (b * b)
    h1id₂ = λ d b e → solve 3 (λ d b e → (((d :* ((b :+ e) :* (b :+ e))) :+ (d :* (e :* e))) :+ ((d :* ((:- (b :+ e)) :* e)) :+ (d :* ((:- (b :+ e)) :* e)))) := (d :* (b :* b))) refl d b e

    -- a + c ≥ 0, b + e < 0 with f² < d g² is impossible.
    H1 : ∀ {a b c e} → T1 (a , b) → T2 (c , e) → c < 0# → b + e < 0# →
      (a + c) * (a + c) < d * ((b + e) * (b + e)) → ⊥
    H1 {a} {b} {c} {e} (0≤a , hb) (0≤e , hc) c<0 g<0 f2 = <-irrefl refl (<-≤-trans a2 hb)
      where
      0≤W : 0# ≤ d * ((- (b + e)) * e)
      0≤W = d≥0* (mul⁺ (neg≥0 g<0) 0≤e)
      XW : (a + c) * (- c) ≤ d * ((- (b + e)) * e)
      XW = sq-bound 0≤W
        (≤-trans (≤-reflexive (h1sq₁ a c))
          (≤-trans (mul-mono (square≥0 (a + c)) (square≥0 c) (<⇒≤ f2) hc)
            (≤-reflexive (h1sq₂ d b e))))
      a2 : a * a < d * (b * b)
      a2 = <-≤-trans
        (≤-<-trans (≤-reflexive (h1id₁ a c))
          (+-mono-<-≤ (+-mono-<-≤ f2 hc) (+-mono-≤ XW XW)))
        (≤-reflexive (h1id₂ d b e))

    h2sq₁ : ∀ d b e → d * ((b + e) * (- b)) * (d * ((b + e) * (- b))) ≡ d * ((b + e) * (b + e)) * (d * (b * b))
    h2sq₁ = λ d b e → solve 3 (λ d b e → ((d :* ((b :+ e) :* (:- b))) :* (d :* ((b :+ e) :* (:- b)))) := ((d :* ((b :+ e) :* (b :+ e))) :* (d :* (b :* b)))) refl d b e
    h2sq₂ : ∀ a c → (- (a + c)) * a * ((- (a + c)) * a) ≡ (a + c) * (a + c) * (a * a)
    h2sq₂ = λ a c → solve 2 (λ a c → (((:- (a :+ c)) :* a) :* ((:- (a :+ c)) :* a)) := (((a :+ c) :* (a :+ c)) :* (a :* a))) refl a c
    h2id₁ : ∀ d b e → d * (e * e) ≡ d * ((b + e) * (b + e)) + d * (b * b) + (d * ((b + e) * (- b)) + d * ((b + e) * (- b)))
    h2id₁ = λ d b e → solve 3 (λ d b e → (d :* (e :* e)) := (((d :* ((b :+ e) :* (b :+ e))) :+ (d :* (b :* b))) :+ ((d :* ((b :+ e) :* (:- b))) :+ (d :* ((b :+ e) :* (:- b)))))) refl d b e
    h2id₂ : ∀ a c → (a + c) * (a + c) + a * a + ((- (a + c)) * a + (- (a + c)) * a) ≡ c * c
    h2id₂ = λ a c → solve 2 (λ a c → ((((a :+ c) :* (a :+ c)) :+ (a :* a)) :+ (((:- (a :+ c)) :* a) :+ ((:- (a :+ c)) :* a))) := (c :* c)) refl a c

    -- a + c < 0 with d g² < f² is impossible for x ∈ T1, y ∈ T2.
    H2 : ∀ {a b c e} → T1 (a , b) → T2 (c , e) → a + c < 0# →
      d * ((b + e) * (b + e)) < (a + c) * (a + c) → ⊥
    H2 {a} {b} {c} {e} (0≤a , hb) (0≤e , hc) f<0 g2 = <-irrefl refl (<-≤-trans lt hc)
      where
      XW : d * ((b + e) * (- b)) ≤ (- (a + c)) * a
      XW = sq-bound (mul⁺ (neg≥0 f<0) 0≤a)
        (≤-trans (≤-reflexive (h2sq₁ d b e))
          (≤-trans (mul-mono (d≥0* (square≥0 (b + e))) (d≥0* (square≥0 b)) (<⇒≤ g2) hb)
            (≤-reflexive (sym (h2sq₂ a c)))))
      lt : d * (e * e) < c * c
      lt = ≤-<-trans (≤-reflexive (h2id₁ d b e))
        (<-≤-trans (+-mono-<-≤ (+-mono-<-≤ g2 hb) (+-mono-≤ XW XW))
          (≤-reflexive (h2id₂ a c)))

  add-12 : ∀ {a b c e} → T1 (a , b) → T2 (c , e) → NN (a + c , b + e)
  add-12 {a} {b} {c} {e} x@(0≤a , hb) y@(0≤e , hc) with split b | split c
  ... | inj₁ 0≤b | inj₁ 0≤c = pp-NN (add⁺ 0≤a 0≤c) (add⁺ 0≤b 0≤e)
  ... | inj₂ b<0 | inj₁ 0≤c with split (b + e)
  ...   | inj₁ 0≤g = pp-NN (add⁺ 0≤a 0≤c) 0≤g
  ...   | inj₂ g<0 = inj₁ (add⁺ 0≤a 0≤c ,
    ≤-trans (d-mono {(b + e) * (b + e)} {b * b} (sq-anti {b} {b + e} (<⇒≤ g<0) (le-add-r {b} {e} 0≤e)))
      (≤-trans hb (sq-le {a + c} {a} 0≤a (le-add-r {a} {c} 0≤c))))
  add-12 {a} {b} {c} {e} x@(0≤a , hb) y@(0≤e , hc) | inj₁ 0≤b | inj₂ c<0 with split (a + c)
  ... | inj₁ 0≤f = pp-NN 0≤f (add⁺ 0≤b 0≤e)
  ... | inj₂ f<0 = inj₂ (add⁺ 0≤b 0≤e ,
    ≤-trans (sq-anti {c} {a + c} (<⇒≤ f<0) (le-add-l {a} {c} 0≤a))
      (≤-trans hc (d-mono {e * e} {(b + e) * (b + e)} (sq-le {b + e} {e} 0≤e (le-add-l {b} {e} 0≤b)))))
  add-12 {a} {b} {c} {e} x@(0≤a , hb) y@(0≤e , hc) | inj₂ b<0 | inj₂ c<0 with split (a + c) | split (b + e)
  ... | inj₁ 0≤f | inj₁ 0≤g = pp-NN 0≤f 0≤g
  ... | inj₂ f<0 | inj₂ g<0 = ⊥-elim (both-neg {a} {b} {c} {e} x y b<0 c<0 f<0 g<0)
  ... | inj₁ 0≤f | inj₂ g<0 with <-cmp ((a + c) * (a + c)) (d * ((b + e) * (b + e)))
  ...   | tri< f2 _ _ = ⊥-elim (H1 {a} {b} {c} {e} x y c<0 g<0 f2)
  ...   | tri≈ _ eq _ = inj₁ (0≤f , ≤-reflexive (sym eq))
  ...   | tri> _ _ g2 = inj₁ (0≤f , <⇒≤ g2)
  add-12 {a} {b} {c} {e} x@(0≤a , hb) y@(0≤e , hc) | inj₂ b<0 | inj₂ c<0 | inj₂ f<0 | inj₁ 0≤g
    with <-cmp (d * ((b + e) * (b + e))) ((a + c) * (a + c))
  ... | tri< g2 _ _ = ⊥-elim (H2 {a} {b} {c} {e} x y f<0 g2)
  ... | tri≈ _ eq _ = inj₂ (0≤g , ≤-reflexive (sym eq))
  ... | tri> _ _ f2 = inj₂ (0≤g , <⇒≤ f2)

  add-NN : ∀ {x y} → NN x → NN y → NN (x ⊕ y)
  add-NN {a , b} {c , e} (inj₁ x) (inj₁ y) = inj₁ (add-11 {a} {b} {c} {e} x y)
  add-NN {a , b} {c , e} (inj₂ x) (inj₂ y) = inj₂ (add-22 {a} {b} {c} {e} x y)
  add-NN {a , b} {c , e} (inj₁ x) (inj₂ y) = add-12 {a} {b} {c} {e} x y
  add-NN {a , b} {c , e} (inj₂ x) (inj₁ y) =
    subst NN (cong₂ _,_ (+-comm c a) (+-comm e b)) (add-12 {c} {e} {a} {b} y x)

  -- Multiplication by √d: σ (p , q) = (d q , p). It is additive, maps the
  -- cone into itself and swaps the sign cases T1 and T2.
  σ : R → R
  σ (p , q) = d * q , p

  private
    d-cancel : ∀ {p q} → d * p ≤ d * q → p ≤ q
    d-cancel = *-cancelˡ-≤-pos d 0<d


    mulT1-id : ∀ d a b c e → (a * c + d * (b * e)) * (a * c + d * (b * e))
      ≡ d * ((a * e + b * c) * (a * e + b * c)) + (a * a + - (d * (b * b))) * (c * c + - (d * (e * e)))
    mulT1-id = λ d a b c e → solve 5 (λ d a b c e → (((a :* c) :+ (d :* (b :* e))) :* ((a :* c) :+ (d :* (b :* e)))) := ((d :* (((a :* e) :+ (b :* c)) :* ((a :* e) :+ (b :* c)))) :+ (((a :* a) :+ (:- (d :* (b :* b)))) :* ((c :* c) :+ (:- (d :* (e :* e))))))) refl d a b c e

    mulT1-first : ∀ d a b c e → a * c + d * (b * e) ≡ a * c + - (d * ((- b) * e))
    mulT1-first = λ d a b c e → solve 5 (λ d a b c e → ((a :* c) :+ (d :* (b :* e))) := ((a :* c) :+ (:- (d :* ((:- b) :* e))))) refl d a b c e

  mul-11 : ∀ {a b c e} → T1 (a , b) → T1 (c , e) → T1 ((a , b) ⊗ (c , e))
  mul-11 {a} {b} {c} {e} (0≤a , hb) (0≤c , he) = first , second
    where
    ac≥ : d * ((- b) * e) ≤ a * c
    ac≥ = cross₁ {a} {(- b)} {c} {e} 0≤a 0≤c (≤-trans (≤-reflexive (cong (d *_) (sq-neg b))) hb) he
    first : 0# ≤ a * c + d * (b * e)
    first = ≤-trans (sub-nonneg ac≥) (≤-reflexive (sym (mulT1-first d a b c e)))
    N : 0# ≤ (a * a + - (d * (b * b))) * (c * c + - (d * (e * e)))
    N = mul⁺ (sub-nonneg hb) (sub-nonneg he)
    second : d * ((a * e + b * c) * (a * e + b * c)) ≤ (a * c + d * (b * e)) * (a * c + d * (b * e))
    second = ≤-trans (le-add-r {d * ((a * e + b * c) * (a * e + b * c))} N)
      (≤-reflexive (sym (mulT1-id d a b c e)))

  private
    σσ-id : ∀ d q → d * q * (d * q) ≡ d * (d * (q * q))
    σσ-id = λ d q → solve 2 (λ d q → ((d :* q) :* (d :* q)) := (d :* (d :* (q :* q)))) refl d q

    σ-reflect : ∀ {p q} → NN (σ (p , q)) → NN (p , q)
    σ-reflect {p} {q} (inj₁ (0≤dq , h)) = inj₂
      (d-cancel (≤-trans (≤-reflexive (*-zeroʳ d)) 0≤dq) ,
       d-cancel (≤-trans h (≤-reflexive (σσ-id d q))))
    σ-reflect {p} {q} (inj₂ (0≤p , h)) = inj₁ (0≤p ,
      d-cancel (≤-trans (≤-reflexive (sym (σσ-id d q))) h))

    -- y ∈ T2 gives σ y ∈ T1.
    σ-T2 : ∀ {c e} → T2 (c , e) → T1 (σ (c , e))
    σ-T2 {c} {e} (0≤e , h) = d≥0* 0≤e ,
      ≤-trans (d-mono h) (≤-reflexive (sym (σσ-id d e)))

    σ-⊗ˡ : ∀ x y → σ x ⊗ y ≡ σ (x ⊗ y)
    σ-⊗ˡ (a , b) (c , e) = cong₂ _,_ (solve-∀' d a b c e) (solve-∀'' d a b c e)
      where
      solve-∀' : ∀ d a b c e → d * b * c + d * (a * e) ≡ d * (a * e + b * c)
      solve-∀' = λ d a b c e → solve 5 (λ d a b c e → (((d :* b) :* c) :+ (d :* (a :* e))) := (d :* ((a :* e) :+ (b :* c)))) refl d a b c e
      solve-∀'' : ∀ d a b c e → d * b * e + a * c ≡ a * c + d * (b * e)
      solve-∀'' = λ d a b c e → solve 5 (λ d a b c e → (((d :* b) :* e) :+ (a :* c)) := ((a :* c) :+ (d :* (b :* e)))) refl d a b c e

    ⊗-comm : ∀ x y → x ⊗ y ≡ y ⊗ x
    ⊗-comm (a , b) (c , e) = cong₂ _,_ (c₁ d a b c e) (c₂ a b c e)
      where
      c₁ : ∀ d a b c e → a * c + d * (b * e) ≡ c * a + d * (e * b)
      c₁ = λ d a b c e → solve 5 (λ d a b c e → ((a :* c) :+ (d :* (b :* e))) := ((c :* a) :+ (d :* (e :* b)))) refl d a b c e
      c₂ : ∀ a b c e → a * e + b * c ≡ c * b + e * a
      c₂ = λ a b c e → solve 4 (λ a b c e → ((a :* e) :+ (b :* c)) := ((c :* b) :+ (e :* a))) refl a b c e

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
  zero-NN = inj₁ (≤-refl , ≤-reflexive (trans d00 (sym (*-zeroˡ 0#))))

  -- Totality of the sign.
  total-NN : ∀ x → NN x ⊎ NN (⊖ x)
  total-NN (p , q) with ≤-total (d * (q * q)) (p * p)
  ... | inj₁ h with split p
  ...   | inj₁ 0≤p = inj₁ (inj₁ (0≤p , h))
  ...   | inj₂ p<0 = inj₂ (inj₁ (neg≥0 p<0 ,
    ≤-trans (≤-reflexive (cong (d *_) (sq-neg q))) (≤-trans h (≤-reflexive (sym (sq-neg p))))))
  total-NN (p , q) | inj₂ h with split q
  ... | inj₁ 0≤q = inj₁ (inj₂ (0≤q , h))
  ... | inj₂ q<0 = inj₂ (inj₂ (neg≥0 q<0 ,
    ≤-trans (≤-reflexive (sq-neg p)) (≤-trans h (≤-reflexive (cong (d *_) (sym (sq-neg q)))))))

  private

    zero-from : ∀ {p} → 0# ≤ p → 0# ≤ - p → p ≡ 0#
    zero-from h k = ≤-antisym (≤0 k) h

    -- p² = d q² gives p = q = 0 (irr); package it.
    via-irr : ∀ {p q} → p * p ≡ d * (q * q) → (p , q) ≡ zeroR
    via-irr {p} {q} eq with irr p q eq
    ... | refl , refl = refl

  -- A nonnegative element whose negative is nonnegative is zero.
  antisym-NN : ∀ {x} → NN x → NN (⊖ x) → x ≡ zeroR
  antisym-NN {p , q} (inj₁ (0≤p , h)) (inj₁ (0≤-p , _)) = via-irr (T1T1 (zero-from 0≤p 0≤-p) h)
    where
    T1T1 : p ≡ 0# → d * (q * q) ≤ p * p → p * p ≡ d * (q * q)
    T1T1 refl h = trans (*-zeroˡ 0#) (sym (≤-antisym (≤-trans h (≤-reflexive (*-zeroˡ 0#))) (d≥0* (square≥0 q))))
  antisym-NN {p , q} (inj₁ (_ , h)) (inj₂ (_ , k)) = via-irr
    (≤-antisym (≤-trans (≤-reflexive (sym (sq-neg p))) (≤-trans k (≤-reflexive (cong (d *_) (sq-neg q))))) h)
  antisym-NN {p , q} (inj₂ (_ , h)) (inj₁ (_ , k)) = via-irr
    (≤-antisym h (≤-trans (≤-reflexive (sym (cong (d *_) (sq-neg q)))) (≤-trans k (≤-reflexive (sq-neg p)))))
  antisym-NN {p , q} (inj₂ (0≤q , h)) (inj₂ (0≤-q , _)) = via-irr (T2T2 (zero-from 0≤q 0≤-q) h)
    where
    T2T2 : q ≡ 0# → p * p ≤ d * (q * q) → p * p ≡ d * (q * q)
    T2T2 refl h = ≤-antisym h (≤-trans (≤-reflexive d00) (square≥0 p))

  private
    sub-zero : ∀ {p q} → p + - q ≡ 0# → p ≡ q
    sub-zero {p} {q} h = trans (back p q) (trans (cong (_+ q) h) (+-identityˡ q))
      where
      back : ∀ p q → p ≡ p + - q + q
      back = λ p q → solve 2 (λ p q → p := ((p :+ (:- q)) :+ q)) refl p q

    pN-id : ∀ d p q r s → p * (r * r + - (d * (s * s))) ≡ r * (p * r + d * (q * s)) + - (d * s * (p * s + q * r))
    pN-id = λ d p q r s → solve 5 (λ d p q r s → (p :* ((r :* r) :+ (:- (d :* (s :* s))))) := ((r :* ((p :* r) :+ (d :* (q :* s)))) :+ (:- ((d :* s) :* ((p :* s) :+ (q :* r)))))) refl d p q r s
    qN-id : ∀ d p q r s → q * (r * r + - (d * (s * s))) ≡ r * (p * s + q * r) + - (s * (p * r + d * (q * s)))
    qN-id = λ d p q r s → solve 5 (λ d p q r s → (q :* ((r :* r) :+ (:- (d :* (s :* s))))) := ((r :* ((p :* s) :+ (q :* r))) :+ (:- (s :* ((p :* r) :+ (d :* (q :* s))))))) refl d p q r s
    zero-pN : ∀ d r s → r * 0# + - (d * s * 0#) ≡ 0#
    zero-pN = λ d r s → solve 3 (λ d r s → ((r :* con (+ 0)) :+ (:- ((d :* s) :* con (+ 0)))) := con (+ 0)) refl d r s
    zero-qN : ∀ r s → r * 0# + - (s * 0#) ≡ 0#
    zero-qN = λ r s → solve 2 (λ r s → ((r :* con (+ 0)) :+ (:- (s :* con (+ 0)))) := con (+ 0)) refl r s

    pN : ∀ p q r s → (p , q) ⊗ (r , s) ≡ zeroR → p * (r * r + - (d * (s * s))) ≡ 0#
    pN p q r s eq = trans (pN-id d p q r s)
      (trans (cong₂ (λ u v → r * u + - (d * s * v)) (cong proj₁ eq) (cong proj₂ eq)) (zero-pN d r s))
    qN : ∀ p q r s → (p , q) ⊗ (r , s) ≡ zeroR → q * (r * r + - (d * (s * s))) ≡ 0#
    qN p q r s eq = trans (qN-id d p q r s)
      (trans (cong₂ (λ u v → r * v + - (s * u)) (cong proj₁ eq) (cong proj₂ eq)) (zero-qN r s))

  private
    dom-core : ∀ {p q r s} (N : Carrier) → N ≡ r * r + - (d * (s * s)) → p * N ≡ 0# → q * N ≡ 0# →
      (p , q) ≡ zeroR ⊎ (r , s) ≡ zeroR
    dom-core {p} {q} {r} {s} N N≡ pN0 qN0 with _≟_ N 0#
    ... | yes N0 = inj₂ (via-irr (sub-zero (trans (sym N≡) N0)))
    ... | no N≢0 = inj₁ (cong₂ _,_ (kill (no-zero-divisors {p} {N} pN0)) (kill (no-zero-divisors {q} {N} qN0)))
      where
      kill : ∀ {t} → t ≡ 0# ⊎ N ≡ 0# → t ≡ 0#
      kill (inj₁ t0) = t0
      kill (inj₂ N0) = ⊥-elim (N≢0 N0)

  -- Carrier[√d] has no zero divisors (d is not a square).
  domain : ∀ {u v} → u ⊗ v ≡ zeroR → u ≡ zeroR ⊎ v ≡ zeroR
  domain {p , q} {r , s} eq = dom-core {p} {q} {r} {s} (r * r + - (d * (s * s))) refl (pN p q r s eq) (qN p q r s eq)

  ------------------------------------------------------------------
  -- The order x ≤ y := NN (y − x)

  infix 4 _≤R_
  _≤R_ : R → R → Set
  x ≤R y = NN (y ⊕ ⊖ x)

  private
    R≡ : ∀ {p q p' q' : Carrier} → p ≡ p' → q ≡ q' → (p , q) ≡ (p' , q')
    R≡ refl refl = refl

  ⊕-assoc : ∀ x y z → (x ⊕ y) ⊕ z ≡ x ⊕ (y ⊕ z)
  ⊕-assoc (a , b) (c , e) (f , g) = R≡ (+-assoc a c f) (+-assoc b e g)

  ⊕-comm : ∀ x y → x ⊕ y ≡ y ⊕ x
  ⊕-comm (a , b) (c , e) = R≡ (+-comm a c) (+-comm b e)

  ⊕-identityˡ : ∀ x → zeroR ⊕ x ≡ x
  ⊕-identityˡ (a , b) = R≡ (+-identityˡ a) (+-identityˡ b)

  ⊕-inverseʳ : ∀ x → x ⊕ ⊖ x ≡ zeroR
  ⊕-inverseʳ (a , b) = R≡ (+-inverseʳ a) (+-inverseʳ b)

  private
    sub-trans : ∀ x y z → (z ⊕ ⊖ y) ⊕ (y ⊕ ⊖ x) ≡ z ⊕ ⊖ x
    sub-trans (a , b) (c , e) (f , g) = R≡ (s a c f) (s b e g)
      where
      s : ∀ a c f → (f + - c) + (c + - a) ≡ f + - a
      s = λ a c f → solve 3 (λ a c f → ((f :+ (:- c)) :+ (c :+ (:- a))) := (f :+ (:- a))) refl a c f

    sub-mono : ∀ x y u v → (y ⊕ ⊖ x) ⊕ (v ⊕ ⊖ u) ≡ (y ⊕ v) ⊕ ⊖ (x ⊕ u)
    sub-mono (a , b) (c , e) (f , g) (h , i) = R≡ (s a c f h) (s b e g i)
      where
      s : ∀ a c f h → (c + - a) + (h + - f) ≡ (c + h) + - (a + f)
      s = λ a c f h → solve 4 (λ a c f h → ((c :+ (:- a)) :+ (h :+ (:- f))) := ((c :+ h) :+ (:- (a :+ f)))) refl a c f h

    sub-flip : ∀ x y → x ⊕ ⊖ y ≡ ⊖ (y ⊕ ⊖ x)
    sub-flip (a , b) (c , e) = R≡ (s a c) (s b e)
      where
      s : ∀ a c → a + - c ≡ - (c + - a)
      s = λ a c → solve 2 (λ a c → (a :+ (:- c)) := (:- (c :+ (:- a)))) refl a c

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
    plus-zero : ∀ x y → x ⊕ y ≡ zeroR → y ≡ ⊖ x
    plus-zero (p , q) (r , s) eq = R≡ (back p r (cong proj₁ eq)) (back q s (cong proj₂ eq))
      where
      back : ∀ p r → p + r ≡ 0# → r ≡ - p
      back p r h = trans (b p r) (trans (cong (_+ - p) h) (+-identityˡ (- p)))
        where
        b : ∀ p r → r ≡ (p + r) + - p
        b = λ p r → solve 2 (λ p r → r := ((p :+ r) :+ (:- p))) refl p r


  ------------------------------------------------------------------
  -- Rational elements

  private
    d0 : d * (0# * 0#) ≡ 0#
    d0 = d00

  emb-NN : ∀ {r} → 0# ≤ r → NN (emb r)
  emb-NN {r} 0≤r = inj₁ (0≤r , ≤-trans (≤-reflexive d0) (square≥0 r))

  emb-⊕ : ∀ p q → emb p ⊕ emb q ≡ emb (p + q)
  emb-⊕ p q = cong (λ t → p + q , t) (+-identityˡ 0#)

  emb-⊖ : ∀ p → ⊖ emb p ≡ emb (- p)
  emb-⊖ p = cong (λ t → - p , t) (trans (sym (+-identityˡ (- 0#))) (+-inverseʳ 0#))

  emb-⊗ : ∀ p q → emb p ⊗ emb q ≡ emb (p * q)
  emb-⊗ p q = cong₂ _,_ (trans (cong (λ t → p * q + t) d0) (+-identityʳ (p * q)))
                        (trans (cong₂ _+_ (*-zeroʳ p) (*-zeroˡ q)) (+-identityˡ 0#))

  emb-≤ : ∀ {p q} → p ≤ q → emb p ≤R emb q
  emb-≤ {p} {q} h = subst NN (sym (trans (cong (emb q ⊕_) (emb-⊖ p)) (emb-⊕ q (- p)))) (emb-NN (sub-nonneg h))

  -- Cancellation facts used by clients.
  diff-zero : ∀ {x y} → y ⊕ ⊖ x ≡ zeroR → x ≡ y
  diff-zero = sub-zero-R

  sum-zero : ∀ x y → x ⊕ y ≡ zeroR → y ≡ ⊖ x
  sum-zero = plus-zero

  ------------------------------------------------------------------
  -- K[√d] is again an ordered domain

  oneR : R
  oneR = 1# , 0#

  private
    ⊖-zero : ⊖ zeroR ≡ zeroR
    ⊖-zero = R≡ neg0 neg0
      where
      neg0 : - 0# ≡ 0#
      neg0 = trans (sym (+-identityˡ (- 0#))) (+-inverseʳ 0#)

  ≥0⇒NN : ∀ {x} → zeroR ≤R x → NN x
  ≥0⇒NN {x} h = subst NN (trans (cong (x ⊕_) ⊖-zero) (trans (⊕-comm x zeroR) (⊕-identityˡ x))) h

  NN⇒≥0 : ∀ {x} → NN x → zeroR ≤R x
  NN⇒≥0 {x} h = subst NN (sym (trans (cong (x ⊕_) ⊖-zero) (trans (⊕-comm x zeroR) (⊕-identityˡ x)))) h

  ⊗-comm-R : ∀ x y → x ⊗ y ≡ y ⊗ x
  ⊗-comm-R = ⊗-comm

  private
    ⊗-assoc : ∀ x y z → (x ⊗ y) ⊗ z ≡ x ⊗ (y ⊗ z)
    ⊗-assoc (a , b) (c , e) (f , g) = R≡ (s₁ d a b c e f g) (s₂ d a b c e f g)
      where
      s₁ : ∀ d a b c e f g → (a * c + d * (b * e)) * f + d * ((a * e + b * c) * g)
           ≡ a * (c * f + d * (e * g)) + d * (b * (c * g + e * f))
      s₁ = λ d a b c e f g → solve 7 (λ d a b c e f g → ((((a :* c) :+ (d :* (b :* e))) :* f) :+ (d :* (((a :* e) :+ (b :* c)) :* g))) := ((a :* ((c :* f) :+ (d :* (e :* g)))) :+ (d :* (b :* ((c :* g) :+ (e :* f)))))) refl d a b c e f g
      s₂ : ∀ d a b c e f g → (a * c + d * (b * e)) * g + (a * e + b * c) * f
           ≡ a * (c * g + e * f) + b * (c * f + d * (e * g))
      s₂ = λ d a b c e f g → solve 7 (λ d a b c e f g → ((((a :* c) :+ (d :* (b :* e))) :* g) :+ (((a :* e) :+ (b :* c)) :* f)) := ((a :* ((c :* g) :+ (e :* f))) :+ (b :* ((c :* f) :+ (d :* (e :* g)))))) refl d a b c e f g

    ⊗-identityˡ : ∀ x → oneR ⊗ x ≡ x
    ⊗-identityˡ (c , e) = R≡ (s₁ d c e) (s₂ c e)
      where
      s₁ : ∀ d c e → 1# * c + d * (0# * e) ≡ c
      s₁ = λ d c e → solve 3 (λ d c e → ((con (+ 1) :* c) :+ (d :* (con (+ 0) :* e))) := c) refl d c e
      s₂ : ∀ c e → 1# * e + 0# * c ≡ e
      s₂ = λ c e → solve 2 (λ c e → ((con (+ 1) :* e) :+ (con (+ 0) :* c)) := e) refl c e

    ⊗-distribˡ : ∀ x y z → x ⊗ (y ⊕ z) ≡ (x ⊗ y) ⊕ (x ⊗ z)
    ⊗-distribˡ (a , b) (c , e) (f , g) = R≡ (s₁ d a b c e f g) (s₂ a b c e f g)
      where
      s₁ : ∀ d a b c e f g → a * (c + f) + d * (b * (e + g)) ≡ (a * c + d * (b * e)) + (a * f + d * (b * g))
      s₁ = λ d a b c e f g → solve 7 (λ d a b c e f g → ((a :* (c :+ f)) :+ (d :* (b :* (e :+ g)))) := (((a :* c) :+ (d :* (b :* e))) :+ ((a :* f) :+ (d :* (b :* g))))) refl d a b c e f g
      s₂ : ∀ a b c e f g → a * (e + g) + b * (c + f) ≡ (a * e + b * c) + (a * g + b * f)
      s₂ = λ a b c e f g → solve 6 (λ a b c e f g → ((a :* (e :+ g)) :+ (b :* (c :+ f))) := (((a :* e) :+ (b :* c)) :+ ((a :* g) :+ (b :* f)))) refl a b c e f g

    ⊕-identityʳ : ∀ x → x ⊕ zeroR ≡ x
    ⊕-identityʳ x = trans (⊕-comm x zeroR) (⊕-identityˡ x)

    ⊕-inverseˡ : ∀ x → ⊖ x ⊕ x ≡ zeroR
    ⊕-inverseˡ x = trans (⊕-comm (⊖ x) x) (⊕-inverseʳ x)

    ≤R-dec : ∀ x y → Dec (x ≤R y)
    ≤R-dec x y = NN-dec (y ⊕ ⊖ x)
      where
      NN-dec : ∀ z → Dec (NN z)
      NN-dec (a , b) = (((0# ≤? a) ×? (d * (b * b) ≤? (a * a))) ⊎? ((0# ≤? b) ×? ((a * a) ≤? (d * (b * b)))))

    ≡R-dec : ∀ (x y : R) → Dec (x ≡ y)
    ≡R-dec = ≡-dec _≟_ _≟_

  isRingR : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ zeroR oneR
  isRingR = record
    { isRing = record
      { +-isAbelianGroup = record
        { isGroup = record
          { isMonoid = record
            { isSemigroup = record
              { isMagma = record { isEquivalence = PE.isEquivalence ; ∙-cong = cong₂ _⊕_ }
              ; assoc = ⊕-assoc }
            ; identity = ⊕-identityˡ , ⊕-identityʳ }
          ; inverse = ⊕-inverseˡ , ⊕-inverseʳ
          ; ⁻¹-cong = cong ⊖_ }
        ; comm = ⊕-comm }
      ; *-cong = cong₂ _⊗_
      ; *-assoc = ⊗-assoc
      ; *-identity = ⊗-identityˡ , (λ x → trans (⊗-comm x oneR) (⊗-identityˡ x))
      ; distrib = ⊗-distribˡ , (λ x y z → trans (⊗-comm (y ⊕ z) x) (trans (⊗-distribˡ x y z) (cong₂ _⊕_ (⊗-comm x y) (⊗-comm x z))))}
    ; *-comm = ⊗-comm }

  isOrderR : IsDecTotalOrder _≡_ _≤R_
  isOrderR = record
    { isTotalOrder = record
      { isPartialOrder = record
        { isPreorder = record
          { isEquivalence = PE.isEquivalence
          ; reflexive = λ {x} {y} e → ≤R-reflexive {x} {y} e
          ; trans = λ {x} {y} {z} h k → ≤R-trans {x} {y} {z} h k }
        ; antisym = λ {x} {y} h k → ≤R-antisym {x} {y} h k }
      ; total = ≤R-total }
    ; _≟_ = ≡R-dec
    ; _≤?_ = ≤R-dec }

  extension : OrderedDomain
  extension = record
    { Carrier = R ; _+_ = _⊕_ ; _*_ = _⊗_ ; -_ = ⊖_ ; 0# = zeroR ; 1# = oneR ; _≤_ = _≤R_
    ; isCommutativeRing = isRingR
    ; isDecTotalOrder = isOrderR
    ; +-mono-≤ = λ {x} {y} {u} {v} h k → +-mono-≤R {x} {y} {u} {v} h k
    ; mul⁺ = λ {a} {b} ha hb → NN⇒≥0 {a ⊗ b} (mul-NN {a} {b} (≥0⇒NN {a} ha) (≥0⇒NN {b} hb))
    ; no-zero-divisors = domain }
