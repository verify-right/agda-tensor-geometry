{-# OPTIONS --safe --without-K #-}
-- Ordered integral domains with decidable total order.
--
-- `OrderedDomain` is the interface used by the quadratic extensions of
-- Arithmetic.RadicalOrderOver: a commutative ring with propositional
-- equality, a decidable total order compatible with + and with products of
-- nonnegatives, and no zero divisors. ℚ and every extension K[√d] of
-- Arithmetic.RadicalOrderOver are instances.
--
-- `Lemmas K` derives the order facts about squares and products that the
-- sign analysis of a + b√d needs. In particular, sqrt-monotone
-- (0 ≤ x, 0 ≤ y, x² ≤ y² imply x ≤ y) is derived from totality and the
-- absence of zero divisors; it is not an assumption.
module Arithmetic.OrderedDomain where

open import Algebra.Bundles using (CommutativeRing)
open import Data.Integer.Base using (+_)
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Empty using (⊥-elim)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Level using (0ℓ)
import Polynomial.IntegerSolver as IS
open import Relation.Binary.Definitions using (Tri; tri<; tri≈; tri>)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong; cong₂; subst)
open import Relation.Binary.Core using (Rel)
open import Relation.Binary.Structures using (IsDecTotalOrder)
open import Relation.Nullary using (yes; no; ¬_)

record OrderedDomain : Set₁ where
  infix 4 _≤_
  infixl 6 _+_
  infixl 7 _*_
  field
    Carrier : Set
    _+_ _*_ : Carrier → Carrier → Carrier
    -_ : Carrier → Carrier
    0# 1# : Carrier
    _≤_ : Rel Carrier 0ℓ
    isCommutativeRing : IsCommutativeRing _≡_ _+_ _*_ -_ 0# 1#
    isDecTotalOrder : IsDecTotalOrder _≡_ _≤_
    +-mono-≤ : ∀ {x y u v} → x ≤ y → u ≤ v → x + u ≤ y + v
    mul⁺ : ∀ {a b} → 0# ≤ a → 0# ≤ b → 0# ≤ a * b
    no-zero-divisors : ∀ {a b} → a * b ≡ 0# → a ≡ 0# ⊎ b ≡ 0#

  commutativeRing : CommutativeRing 0ℓ 0ℓ
  commutativeRing = record
    { Carrier = Carrier ; _≈_ = _≡_ ; _+_ = _+_ ; _*_ = _*_ ; -_ = -_
    ; 0# = 0# ; 1# = 1# ; isCommutativeRing = isCommutativeRing }

module Lemmas (K : OrderedDomain) where
  open OrderedDomain K
  open IsDecTotalOrder isDecTotalOrder public
    using (_≟_; _≤?_)
    renaming (refl to ≤-refl; trans to ≤-trans; antisym to ≤-antisym
             ; total to ≤-total; reflexive to ≤-reflexive)
  open IsCommutativeRing isCommutativeRing public
    using (+-identityˡ; +-identityʳ; +-comm; +-assoc; *-comm; +-cong; *-cong; -‿cong)
    renaming (zeroˡ to *-zeroˡ; zeroʳ to *-zeroʳ; -‿inverseʳ to +-inverseʳ)
  module S = IS commutativeRing

  ----------------------------------------------------------------
  -- Strict order: a < b iff a ≤ b and a ≢ b

  infix 4 _<_
  _<_ : Carrier → Carrier → Set
  a < b = a ≤ b × a ≢ b

  <⇒≤ : ∀ {a b} → a < b → a ≤ b
  <⇒≤ = proj₁

  <-irrefl : ∀ {a b} → a ≡ b → ¬ (a < b)
  <-irrefl e (_ , ne) = ne e

  <-≤-trans : ∀ {a b c} → a < b → b ≤ c → a < c
  <-≤-trans (ab , ne) bc = ≤-trans ab bc , λ e → ne (≤-antisym ab (subst (_ ≤_) (sym e) bc))

  ≤-<-trans : ∀ {a b c} → a ≤ b → b < c → a < c
  ≤-<-trans ab (bc , ne) = ≤-trans ab bc , λ e → ne (≤-antisym bc (subst (_≤ _) e ab))

  <-trans : ∀ {a b c} → a < b → b < c → a < c
  <-trans ab bc = <-≤-trans ab (<⇒≤ bc)

  <-cmp : ∀ a b → Tri (a < b) (a ≡ b) (b < a)
  <-cmp a b with a ≟ b
  ... | yes e = tri≈ (λ h → proj₂ h e) e (λ h → proj₂ h (sym e))
  ... | no ne with ≤-total a b
  ...   | inj₁ ab = tri< (ab , ne) ne (λ h → ne (≤-antisym ab (proj₁ h)))
  ...   | inj₂ ba = tri> (λ h → ne (≤-antisym (proj₁ h) ba)) ne (ba , (λ e → ne (sym e)))

  ----------------------------------------------------------------
  -- Additive order facts

  +-monoˡ-≤ : ∀ {x y} c → x ≤ y → x + c ≤ y + c
  +-monoˡ-≤ c h = +-mono-≤ h ≤-refl

  +-monoʳ-≤ : ∀ {x y} c → x ≤ y → c + x ≤ c + y
  +-monoʳ-≤ c h = +-mono-≤ ≤-refl h

  open S using (solve; _:+_; _:*_; :-_; _:=_; con)

  private
    +-cancel-id : ∀ p c → p ≡ p + c + - c
    +-cancel-id = λ p c → solve 2 (λ p c → p := ((p :+ c) :+ (:- c))) refl p c

  +-cancelʳ : ∀ {x y} c → x + c ≡ y + c → x ≡ y
  +-cancelʳ {x} {y} c e = trans (+-cancel-id x c) (trans (cong (_+ - c) e) (sym (+-cancel-id y c)))

  sub-nonneg : ∀ {p q} → p ≤ q → 0# ≤ q + - p
  sub-nonneg {p} {q} h = ≤-trans (≤-reflexive (sym (+-inverseʳ p))) (+-monoˡ-≤ (- p) h)

  nonneg-sub : ∀ {p q} → 0# ≤ q + - p → p ≤ q
  nonneg-sub {p} {q} h = ≤-trans (≤-reflexive (sym (+-identityˡ p)))
    (≤-trans (+-monoˡ-≤ p h) (≤-reflexive (back p q)))
    where
    back : ∀ p q → q + - p + p ≡ q
    back = λ p q → solve 2 (λ p q → ((q :+ (:- p)) :+ p) := q) refl p q

  neg-antimono-≤ : ∀ {x y} → x ≤ y → - y ≤ - x
  neg-antimono-≤ {x} {y} h = ≤-trans (≤-reflexive (e1 x y)) (≤-trans (+-monoˡ-≤ (- x + - y) h) (≤-reflexive (e2 x y)))
    where
    e1 : ∀ x y → - y ≡ x + (- x + - y)
    e1 = λ x y → solve 2 (λ x y → (:- y) := (x :+ ((:- x) :+ (:- y)))) refl x y
    e2 : ∀ x y → y + (- x + - y) ≡ - x
    e2 = λ x y → solve 2 (λ x y → (y :+ ((:- x) :+ (:- y))) := (:- x)) refl x y

  add⁺ : ∀ {a b} → 0# ≤ a → 0# ≤ b → 0# ≤ a + b
  add⁺ ha hb = ≤-trans (≤-reflexive (sym (+-identityˡ 0#))) (+-mono-≤ ha hb)

  +-mono-<-≤ : ∀ {x y u v} → x < y → u ≤ v → x + u < y + v
  +-mono-<-≤ {x} {y} {u} {v} (xy , ne) uv = +-mono-≤ xy uv , λ e → ne (+-cancelʳ v (≤-antisym
    (+-monoˡ-≤ v xy)
    (≤-trans (≤-reflexive (sym e)) (+-monoʳ-≤ x uv))))

  +-monoˡ-< : ∀ {x y} c → x < y → x + c < y + c
  +-monoˡ-< {x} {y} c (xy , ne) = +-monoˡ-≤ c xy , λ e → ne (+-cancelʳ c e)

  -- products with nonnegatives
  *-monoˡ-≤-nonneg : ∀ {p q} c → 0# ≤ c → p ≤ q → c * p ≤ c * q
  *-monoˡ-≤-nonneg {p} {q} c hc h = nonneg-sub (≤-trans (mul⁺ hc (sub-nonneg h)) (≤-reflexive (id c p q)))
    where
    id : ∀ c p q → c * (q + - p) ≡ c * q + - (c * p)
    id = λ c p q → solve 3 (λ c p q → (c :* (q :+ (:- p))) := ((c :* q) :+ (:- (c :* p)))) refl c p q

  *-monoʳ-≤-nonneg : ∀ {p q} c → 0# ≤ c → p ≤ q → p * c ≤ q * c
  *-monoʳ-≤-nonneg {p} {q} c hc h = ≤-trans (≤-reflexive (*-comm p c)) (≤-trans (*-monoˡ-≤-nonneg c hc h) (≤-reflexive (*-comm c q)))

  mul-mono : ∀ {p P q Q} → 0# ≤ p → 0# ≤ q → p ≤ P → q ≤ Q → p * q ≤ P * Q
  mul-mono {p} {P} {q} {Q} hp hq pP qQ =
    ≤-trans (*-monoʳ-≤-nonneg q hq pP) (*-monoˡ-≤-nonneg P (≤-trans hp pP) qQ)

  sq-neg : ∀ p → (- p) * (- p) ≡ p * p
  sq-neg = λ p → solve 1 (λ p → ((:- p) :* (:- p)) := (p :* p)) refl p

  ≤0 : ∀ {p} → 0# ≤ - p → p ≤ 0#
  ≤0 {p} h = ≤-trans (≤-reflexive (sym (negneg p))) (≤-trans (neg-antimono-≤ h) (≤-reflexive neg0))
    where
    negneg : ∀ p → - (- p) ≡ p
    negneg = λ p → solve 1 (λ p → (:- (:- p)) := p) refl p
    neg0 : - 0# ≡ 0#
    neg0 = trans (sym (+-identityˡ (- 0#))) (+-inverseʳ 0#)

  neg-nonneg : ∀ {q} → q ≤ 0# → 0# ≤ - q
  neg-nonneg {q} h = ≤-trans (≤-reflexive (sym neg0)) (neg-antimono-≤ h)
    where
    neg0 : - 0# ≡ 0#
    neg0 = trans (sym (+-identityˡ (- 0#))) (+-inverseʳ 0#)

  square≥0 : ∀ p → 0# ≤ p * p
  square≥0 p with ≤-total 0# p
  ... | inj₁ h = mul⁺ h h
  ... | inj₂ h = ≤-trans (mul⁺ (neg-nonneg h) (neg-nonneg h)) (≤-reflexive (sq-neg p))

  sq-le : ∀ {u v} → 0# ≤ v → v ≤ u → v * v ≤ u * u
  sq-le hv vu = mul-mono hv hv vu vu

  sq-anti : ∀ {p q} → q ≤ 0# → p ≤ q → q * q ≤ p * p
  sq-anti {p} {q} q≤0 p≤q = ≤-trans (≤-reflexive (sym (sq-neg q)))
    (≤-trans (sq-le {u = - p} {v = - q} (neg-nonneg q≤0) (neg-antimono-≤ p≤q)) (≤-reflexive (sq-neg p)))

  -- cancellation by a nonzero factor
  *-cancelˡ : ∀ {c p q} → c ≢ 0# → c * p ≡ c * q → p ≡ q
  *-cancelˡ {c} {p} {q} c≢0 e with no-zero-divisors {c} {p + - q} (trans (dist c p q) (trans (cong (λ t → t + - (c * q)) e) (+-inverseʳ (c * q))))
    where
    dist : ∀ c p q → c * (p + - q) ≡ c * p + - (c * q)
    dist = λ c p q → solve 3 (λ c p q → (c :* (p :+ (:- q))) := ((c :* p) :+ (:- (c :* q)))) refl c p q
  ... | inj₁ c0 = ⊥-elim (c≢0 c0)
  ... | inj₂ pq = trans (+-cancel-id p (- q)) (trans (cong (_+ - (- q)) pq) (trans (+-identityˡ _) (neg-neg q)))
    where
    neg-neg : ∀ q → - (- q) ≡ q
    neg-neg = λ q → solve 1 (λ q → (:- (:- q)) := q) refl q

  -- x² = y² with x, y ≥ 0 forces x = y
  sq-eq-nonneg : ∀ {x y} → 0# ≤ x → 0# ≤ y → x * x ≡ y * y → x ≡ y
  sq-eq-nonneg {x} {y} 0≤x 0≤y e with no-zero-divisors {x + - y} {x + y} (trans (fac x y) (trans (cong (λ t → t + - (y * y)) e) (+-inverseʳ (y * y))))
    where
    fac : ∀ x y → (x + - y) * (x + y) ≡ x * x + - (y * y)
    fac = λ x y → solve 2 (λ x y → ((x :+ (:- y)) :* (x :+ y)) := ((x :* x) :+ (:- (y :* y)))) refl x y
  ... | inj₂ s0 = trans x0 (sym y0)
    where
    x0 : x ≡ 0#
    x0 = ≤-antisym (≤-trans (≤-reflexive (sym (+-identityʳ x))) (≤-trans (+-monoʳ-≤ x 0≤y) (≤-reflexive s0))) 0≤x
    y0 : y ≡ 0#
    y0 = ≤-antisym (≤-trans (≤-reflexive (sym (+-identityˡ y))) (≤-trans (+-monoˡ-≤ y 0≤x) (≤-reflexive s0))) 0≤y
  ... | inj₁ d0 = trans (+-cancel-id x (- y)) (trans (cong (_+ - (- y)) d0) (trans (+-identityˡ _) (nn y)))
    where
    nn : ∀ y → - (- y) ≡ y
    nn = λ y → solve 1 (λ y → (:- (:- y)) := y) refl y

  sqrt-monotone : ∀ {x y} → 0# ≤ x → 0# ≤ y → x * x ≤ y * y → x ≤ y
  sqrt-monotone {x} {y} 0≤x 0≤y h with ≤-total x y
  ... | inj₁ xy = xy
  ... | inj₂ yx = ≤-reflexive (sq-eq-nonneg 0≤x 0≤y (≤-antisym h (sq-le 0≤y yx)))

  sq-lt : ∀ {u v} → 0# ≤ u → u < v → u * u < v * v
  sq-lt {u} {v} 0≤u (uv , ne) = sq-le {u = v} {v = u} 0≤u uv , λ e → ne (sq-eq-nonneg 0≤u (≤-trans 0≤u uv) e)

  -- multiplication by a positive element
  *-monoʳ-<-pos : ∀ {p q} c → 0# < c → p < q → c * p < c * q
  *-monoʳ-<-pos {p} {q} c (0≤c , 0≢c) (pq , ne) = *-monoˡ-≤-nonneg c 0≤c pq , λ e → ne (*-cancelˡ (λ c0 → 0≢c (sym c0)) e)

  *-cancelˡ-≤-pos : ∀ {p q} c → 0# < c → c * p ≤ c * q → p ≤ q
  *-cancelˡ-≤-pos {p} {q} c (0≤c , 0≢c) h with ≤-total p q
  ... | inj₁ pq = pq
  ... | inj₂ qp = ≤-reflexive (*-cancelˡ (λ c0 → 0≢c (sym c0)) (≤-antisym h (*-monoˡ-≤-nonneg c 0≤c qp)) ) 

