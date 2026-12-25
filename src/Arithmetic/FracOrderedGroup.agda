{-# OPTIONS --safe --without-K #-}
-- The fractions over an ordered domain K form an ordered abelian group.
--
-- A fraction num/den (den ≠ 0, Arithmetic.CroftonPrice.Frac) is nonnegative when
-- 0 ≤ num·den.  Together with ⊞, ⊟ and equality ≈ (cross-multiplication) this is an
-- `OrderedAbGroup`.  The key step is that 0 ≤ t·d² implies 0 ≤ t for d ≠ 0, which uses only
-- totality of the order and the absence of zero divisors.
module Arithmetic.FracOrderedGroup where

open import Algebra.Bundles using (AbelianGroup)
open import Algebra.Structures using (IsAbelianGroup)
import Arithmetic.CroftonPrice as CP
import Arithmetic.CroftonSum as CS
open import Arithmetic.OrderedAbGroup
open import Arithmetic.OrderedDomain using (OrderedDomain; module Lemmas)
open import Arithmetic.OrderedDomainLength using (Embedding)
open import Data.Empty using (⊥-elim)
open import Data.Integer.Base using (+_)
open import Data.Product.Base using (_,_)
open import Data.Sum.Base using (inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong; subst)

module _ (K : OrderedDomain) (E : Embedding K) where
  open OrderedDomain K
  open Lemmas K
  open CP.Frac
  open CP using (_/_[_])
  open S using (solve; _:+_; _:*_; :-_; _:=_; con)
  private
    Frac = CP.Frac K E
    infix 4 _≈_
    _≈_ = CP._≈_ K E
    infixl 6 _⊞_
    _⊞_ = CP._⊞_ K E
    fr = CP.fr K E
    ≈-refl : ∀ {x} → x ≈ x
    ≈-refl {x} = CP.≈-refl K E {x}
    ≈-sym : ∀ {x y} → x ≈ y → y ≈ x
    ≈-sym {x} {y} = CP.≈-sym K E {x} {y}
    ≈-trans : ∀ {x y z} → x ≈ y → y ≈ z → x ≈ z
    ≈-trans {x} {y} {z} = CP.≈-trans K E {x} {y} {z}

  negF : Frac → Frac
  negF x = (- num x) / den x [ den≢0 x ]

  -- 0 ≤ t·d² ⇒ 0 ≤ t
  sq-cancel : ∀ {t d} → d ≢ 0# → 0# ≤ t * (d * d) → 0# ≤ t
  sq-cancel {t} {d} d≠0 h with ≤-total 0# t
  ... | inj₁ ok = ok
  ... | inj₂ t≤0 = go
    where
    n≥0 : 0# ≤ (- t) * (d * d)
    n≥0 = mul⁺ (neg-nonneg t≤0) (square≥0 d)
    neg-mul : ∀ a b → (- a) * b ≡ - (a * b)
    neg-mul = λ a b → solve 2 (λ a b → ((:- a) :* b) := (:- (a :* b))) refl a b
    le0 : t * (d * d) ≤ 0#
    le0 = ≤0 (≤-trans n≥0 (≤-reflexive (neg-mul t (d * d))))
    eq0 : t * (d * d) ≡ 0#
    eq0 = ≤-antisym le0 h
    go : 0# ≤ t
    go with no-zero-divisors eq0
    ... | inj₁ t0 = ≤-reflexive (sym t0)
    ... | inj₂ dd0 with no-zero-divisors dd0
    ...   | inj₁ z = ⊥-elim (d≠0 z)
    ...   | inj₂ z = ⊥-elim (d≠0 z)

  P : Frac → Set
  P x = 0# ≤ num x * den x

  P-cong : ∀ {x y} → x ≈ y → P x → P y
  P-cong {x} {y} h px = sq-cancel (den≢0 x) (subst (0# ≤_) (sym (e (num x) (den x) (num y) (den y) (sym h))) (mul⁺ px (square≥0 (den y))))
    where
    e : ∀ nx dx ny dy → ny * dx ≡ nx * dy → (ny * dy) * (dx * dx) ≡ (nx * dx) * (dy * dy)
    e nx dx ny dy h = trans (solve 4 (λ nx dx ny dy → ((ny :* dy) :* (dx :* dx)) := (((ny :* dx) :* dy) :* dx)) refl nx dx ny dy)
      (trans (cong (λ z → (z * dy) * dx) h) (solve 4 (λ nx dx ny dy → (((nx :* dy) :* dy) :* dx) := ((nx :* dx) :* (dy :* dy))) refl nx dx ny dy))

  P-0 : P (fr 0#)
  P-0 = ≤-reflexive (sym (*-zeroˡ 1#))

  P-+ : ∀ {x y} → P x → P y → P (x ⊞ y)
  P-+ {x} {y} px py = subst (0# ≤_) (sym (e (num x) (den x) (num y) (den y)))
    (≤-trans (≤-reflexive (sym (+-identityˡ 0#))) (+-mono-≤ (mul⁺ px (square≥0 (den y))) (mul⁺ py (square≥0 (den x)))))
    where
    e : ∀ nx dx ny dy → (nx * dy + ny * dx) * (dx * dy) ≡ (nx * dx) * (dy * dy) + (ny * dy) * (dx * dx)
    e = λ nx dx ny dy → solve 4 (λ nx dx ny dy → ((nx :* dy) :+ (ny :* dx)) :* (dx :* dy)
          := ((nx :* dx) :* (dy :* dy)) :+ ((ny :* dy) :* (dx :* dx))) refl nx dx ny dy

  P-antisym : ∀ {x} → P x → P (negF x) → x ≈ fr 0#
  P-antisym {x} px pn = trans (cong (_* 1#) z) (trans (*-zeroˡ 1#) (sym (*-zeroˡ (den x))))
    where
    pn′ : 0# ≤ - (num x * den x)
    pn′ = ≤-trans pn (≤-reflexive (solve 2 (λ a b → ((:- a) :* b) := (:- (a :* b))) refl (num x) (den x)))
    xd0 : num x * den x ≡ 0#
    xd0 = ≤-antisym (≤-trans (≤0 pn′) ≤-refl) px
    z : num x ≡ 0#
    z with no-zero-divisors xd0
    ... | inj₁ a = a
    ... | inj₂ b = ⊥-elim (den≢0 x b)

  ⊞-identityˡ : ∀ x → fr 0# ⊞ x ≈ x
  ⊞-identityˡ x = ≈-trans {fr 0# ⊞ x} {x ⊞ fr 0#} {x} (CS.⊞F-comm K E (fr 0#) x) (CS.⊞F-zeroʳ K E x)

  ⊞-inverseʳ : ∀ x → x ⊞ negF x ≈ fr 0#
  ⊞-inverseʳ x = go (num x) (den x)
    where
    go : ∀ a d → (a * d + (- a) * d) * 1# ≡ 0# * (d * d)
    go = λ a d → solve 2 (λ a d → ((a :* d) :+ ((:- a) :* d)) :* con (+ 1) := con (+ 0) :* (d :* d)) refl a d

  ⊞-inverseˡ : ∀ x → negF x ⊞ x ≈ fr 0#
  ⊞-inverseˡ x = ≈-trans {negF x ⊞ x} {x ⊞ negF x} {fr 0#} (CS.⊞F-comm K E (negF x) x) (⊞-inverseʳ x)

  negF-cong : ∀ {x y} → x ≈ y → negF x ≈ negF y
  negF-cong {x} {y} h = trans (solve 3 (λ a d e → ((:- a) :* e) := (:- (a :* e))) refl (num x) (den x) (den y))
    (trans (cong -_ h) (sym (solve 3 (λ a d e → ((:- a) :* e) := (:- (a :* e))) refl (num y) (den y) (den x))))

  fracAbGroup : AbelianGroup _ _
  fracAbGroup = record
    { Carrier = Frac ; _≈_ = _≈_ ; _∙_ = _⊞_ ; ε = fr 0# ; _⁻¹ = negF
    ; isAbelianGroup = record
      { isGroup = record
        { isMonoid = record
          { isSemigroup = record
            { isMagma = record
              { isEquivalence = record { refl = λ {x} → ≈-refl {x} ; sym = λ {x} {y} → ≈-sym {x} {y} ; trans = λ {x} {y} {z} → ≈-trans {x} {y} {z} }
              ; ∙-cong = λ {x} {x′} {y} {y′} → CS.⊞F-cong K E {x} {x′} {y} {y′} }
            ; assoc = CS.⊞F-assoc K E }
          ; identity = ⊞-identityˡ , CS.⊞F-zeroʳ K E }
        ; inverse = ⊞-inverseˡ , ⊞-inverseʳ
        ; ⁻¹-cong = λ {x} {y} → negF-cong {x} {y} }
      ; comm = CS.⊞F-comm K E }
    }

  fracOrdered : OrderedAbGroup
  fracOrdered = record
    { abGroup = fracAbGroup ; P = P ; P-cong = λ {x} {y} → P-cong {x} {y}
    ; P-0 = P-0 ; P-+ = λ {x} {y} → P-+ {x} {y} ; P-antisym = λ {x} → P-antisym {x} }
