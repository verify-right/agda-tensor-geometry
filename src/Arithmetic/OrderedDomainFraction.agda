{-# OPTIONS --safe --without-K #-}
-- Fractions over an ordered domain K, with addition and subtraction.
--
-- A fraction is a pair (num , den) with den ≠ 0. It equals (num′ , den′) when
-- num·den′ = num′·den. Zero divisors are excluded in K, so this is an equivalence.
--
--   ⊞-comm, ⊞-assoc, ⊞-identityʳ, ⊞-cong    laws of addition up to ≈
--   ⊟-telescope                             (x − y) + (y − z) = x − z
--
-- The order and the group structure are in Arithmetic.FracOrderedGroup. The embedding of ℚ
-- is used only for 1 ≠ 0.
module Arithmetic.OrderedDomainFraction where

open import Arithmetic.OrderedDomain using (OrderedDomain; module Lemmas)
open import Arithmetic.OrderedDomainEmbedding using (Embedding)
open import Data.Empty using (⊥-elim)
open import Data.Integer.Base using (+_)
open import Data.Rational.Base as ℚ using ()
open import Data.Sum.Base using (inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong; cong₂)

module Fractions (K : OrderedDomain) (E : Embedding K) where
  open OrderedDomain K
  open Lemmas K
  open Embedding E
  open S using (solve; _:+_; _:*_; :-_; _:=_; con)

  record Frac : Set where
    constructor _/_[_]
    field
      num den : Carrier
      den≢0   : den ≢ 0#
  open Frac

  infix 4 _≈_
  _≈_ : Frac → Frac → Set
  x ≈ y = num x * den y ≡ num y * den x

  private
    ×≢0 : ∀ {a b} → a ≢ 0# → b ≢ 0# → a * b ≢ 0#
    ×≢0 a≠0 b≠0 p with no-zero-divisors p
    ... | inj₁ z = a≠0 z
    ... | inj₂ z = b≠0 z

    cancel : ∀ {c x y} → c ≢ 0# → c * x ≡ c * y → x ≡ y
    cancel {c} {x} {y} c≠0 h with no-zero-divisors {c} {x + - y} (trans (dist c x y) (trans (cong (λ t → t + - (c * y)) h) (+-inverseʳ (c * y))))
      where dist : ∀ c x y → c * (x + - y) ≡ c * x + - (c * y)
            dist = λ c x y → solve 3 (λ c x y → (c :* (x :+ (:- y))) := ((c :* x) :+ (:- (c :* y)))) refl c x y
    ... | inj₁ z = ⊥-elim (c≠0 z)
    ... | inj₂ z = trans (sym (cancelʳ x y)) (trans (cong (_+ y) z) (+-identityˡ y))
      where cancelʳ : ∀ x y → x + - y + y ≡ x
            cancelʳ = λ x y → solve 2 (λ x y → (((x :+ (:- y)) :+ y)) := x) refl x y

  ≈-refl : ∀ {x} → x ≈ x
  ≈-refl = refl

  ≈-sym : ∀ {x y} → x ≈ y → y ≈ x
  ≈-sym = sym

  ≈-trans : ∀ {x y z} → x ≈ y → y ≈ z → x ≈ z
  ≈-trans {x} {y} {z} p q = cancel (den≢0 y) (trans (e1 (num x) (den z) (den y)) (trans (cong (_* den z) p)
      (trans (e2 (num y) (den x) (den z)) (trans (cong (den x *_) q) (e3 (den x) (num z) (den y))))))
    where
    e1 : ∀ a c b → b * (a * c) ≡ (a * b) * c
    e1 = λ a c b → solve 3 (λ a c b → (b :* (a :* c)) := ((a :* b) :* c)) refl a c b
    e2 : ∀ b a c → (b * a) * c ≡ a * (b * c)
    e2 = λ b a c → solve 3 (λ b a c → ((b :* a) :* c) := (a :* (b :* c))) refl b a c
    e3 : ∀ a c b → a * (c * b) ≡ b * (c * a)
    e3 = λ a c b → solve 3 (λ a c b → (a :* (c :* b)) := (b :* (c :* a))) refl a c b

  infixl 6 _⊞_ _⊟_
  _⊞_ _⊟_ : Frac → Frac → Frac
  x ⊞ y = (num x * den y + num y * den x) / (den x * den y) [ ×≢0 (den≢0 x) (den≢0 y) ]
  x ⊟ y = (num x * den y + - (num y * den x)) / (den x * den y) [ ×≢0 (den≢0 x) (den≢0 y) ]

  -- Congruence of ⊟ in both arguments.
  ⊟-cong : ∀ {x x′ y y′} → x ≈ x′ → y ≈ y′ → x ⊟ y ≈ x′ ⊟ y′
  ⊟-cong {x} {x′} {y} {y′} hx hy =
    trans (re (num x) (den x′) (den y) (den y′) (num y) (den x))
     (trans (cong₂ (λ a b → a * (den y * den y′) + - (b * (den x * den x′))) hx hy)
       (re′ (num x′) (den x) (den y) (den y′) (num y′) (den x′)))
    where
    re : ∀ nx dx′ dy dy′ ny dx → (nx * dy + - (ny * dx)) * (dx′ * dy′)
         ≡ (nx * dx′) * (dy * dy′) + - ((ny * dy′) * (dx * dx′))
    re = λ nx dx′ dy dy′ ny dx → solve 6 (λ nx dx′ dy dy′ ny dx → ((nx :* dy) :+ (:- (ny :* dx))) :* (dx′ :* dy′)
         := ((nx :* dx′) :* (dy :* dy′)) :+ (:- ((ny :* dy′) :* (dx :* dx′)))) refl nx dx′ dy dy′ ny dx
    re′ : ∀ nx′ dx dy dy′ ny′ dx′ → (nx′ * dx) * (dy * dy′) + - ((ny′ * dy) * (dx * dx′))
          ≡ (nx′ * dy′ + - (ny′ * dx′)) * (dx * dy)
    re′ = λ nx′ dx dy dy′ ny′ dx′ → solve 6 (λ nx′ dx dy dy′ ny′ dx′ → ((nx′ :* dx) :* (dy :* dy′)) :+ (:- ((ny′ :* dy) :* (dx :* dx′)))
         := ((nx′ :* dy′) :+ (:- (ny′ :* dx′))) :* (dx :* dy)) refl nx′ dx dy dy′ ny′ dx′

  -- c ⊞ − respects ≈.
  ⊞-congʳ : ∀ {c a b} → a ≈ b → c ⊞ a ≈ c ⊞ b
  ⊞-congʳ {c} {a} {b} h =
    trans (re (num c) (den a) (den c) (num a) (den b))
     (trans (cong (λ t → (num c * den a) * (den c * den b) + (den c * den c) * t) h′)
       (re′ (num c) (den b) (den c) (num b) (den a)))
    where
    h′ : num a * den b ≡ num b * den a
    h′ = h
    re : ∀ nc da dc na db → (nc * da + na * dc) * (dc * db) ≡ (nc * da) * (dc * db) + (dc * dc) * (na * db)
    re = λ nc da dc na db → solve 5 (λ nc da dc na db → ((nc :* da) :+ (na :* dc)) :* (dc :* db)
           := ((nc :* da) :* (dc :* db)) :+ ((dc :* dc) :* (na :* db))) refl nc da dc na db
    re′ : ∀ nc db dc nb da → (nc * da) * (dc * db) + (dc * dc) * (nb * da)
           ≡ (nc * db + nb * dc) * (dc * da)
    re′ = λ nc db dc nb da → solve 5 (λ nc db dc nb da → ((nc :* da) :* (dc :* db)) :+ ((dc :* dc) :* (nb :* da))
           := ((nc :* db) :+ (nb :* dc)) :* (dc :* da)) refl nc db dc nb da

  -- (x − y) + (y − z) = x − z
  ⊟-telescope : ∀ x y z → (x ⊟ y) ⊞ (y ⊟ z) ≈ x ⊟ z
  ⊟-telescope x y z = go (num x) (num y) (num z) (den x) (den y) (den z)
    where
    go : ∀ nx ny nz dx dy dz →
      ((nx * dy + - (ny * dx)) * (dy * dz) + (ny * dz + - (nz * dy)) * (dx * dy)) * (dx * dz)
      ≡ (nx * dz + - (nz * dx)) * ((dx * dy) * (dy * dz))
    go = λ nx ny nz dx dy dz → solve 6 (λ nx ny nz dx dy dz →
      ((((nx :* dy) :+ (:- (ny :* dx))) :* (dy :* dz)) :+ (((ny :* dz) :+ (:- (nz :* dy))) :* (dx :* dy))) :* (dx :* dz)
      := ((nx :* dz) :+ (:- (nz :* dx))) :* ((dx :* dy) :* (dy :* dz))) refl nx ny nz dx dy dz

  1≢0 : 1# ≢ 0#
  1≢0 h = 1≢0ℚ (ι-inj0 (trans ι-1 h))
    where 1≢0ℚ : ℚ.1ℚ ≢ ℚ.0ℚ
          1≢0ℚ ()

  -- the constant fraction a/1
  fr : Carrier → Frac
  fr a = a / 1# [ 1≢0 ]

  ⊞-comm : ∀ x y → x ⊞ y ≈ y ⊞ x
  ⊞-comm x y = go (num x) (num y) (den x) (den y)
    where
    go : ∀ a b c d → (a * d + b * c) * (d * c) ≡ (b * c + a * d) * (c * d)
    go = λ a b c d → solve 4 (λ a b c d → ((a :* d) :+ (b :* c)) :* (d :* c) := ((b :* c) :+ (a :* d)) :* (c :* d)) refl a b c d

  ⊞-congˡ : ∀ {a b c} → a ≈ b → a ⊞ c ≈ b ⊞ c
  ⊞-congˡ {a} {b} {c} h = ≈-trans {a ⊞ c} {c ⊞ a} {b ⊞ c} (⊞-comm a c)
    (≈-trans {c ⊞ a} {c ⊞ b} {b ⊞ c} (⊞-congʳ {c} {a} {b} h) (⊞-comm c b))

  ⊞-cong : ∀ {x x′ y y′} → x ≈ x′ → y ≈ y′ → x ⊞ y ≈ x′ ⊞ y′
  ⊞-cong {x} {x′} {y} {y′} hx hy =
    ≈-trans {x ⊞ y} {x ⊞ y′} {x′ ⊞ y′} (⊞-congʳ {x} {y} {y′} hy) (⊞-congˡ {x} {x′} {y′} hx)

  ⊞-assoc : ∀ x y z → (x ⊞ y) ⊞ z ≈ x ⊞ (y ⊞ z)
  ⊞-assoc x y z = go (num x) (num y) (num z) (den x) (den y) (den z)
    where
    go : ∀ a b c p q r →
      ((a * q + b * p) * r + c * (p * q)) * (p * (q * r)) ≡ (a * (q * r) + (b * r + c * q) * p) * ((p * q) * r)
    go = λ a b c p q r → solve 6 (λ a b c p q r →
      ((((a :* q) :+ (b :* p)) :* r) :+ (c :* (p :* q))) :* (p :* (q :* r))
      := ((a :* (q :* r)) :+ (((b :* r) :+ (c :* q)) :* p)) :* ((p :* q) :* r)) refl a b c p q r

  -- x + 0 = x
  ⊞-identityʳ : ∀ x → x ⊞ fr 0# ≈ x
  ⊞-identityʳ x = go (num x) (den x)
    where
    go : ∀ a d → (a * 1# + 0# * d) * d ≡ a * (d * 1#)
    go = λ a d → solve 2 (λ a d → (((a :* con (+ 1)) :+ (con (+ 0) :* d)) :* d) := (a :* (d :* con (+ 1)))) refl a d

  ⊟-self : ∀ x → x ⊟ x ≈ fr 0#
  ⊟-self x = go (num x) (den x)
    where
    go : ∀ a d → (a * d + - (a * d)) * 1# ≡ 0# * (d * d)
    go = λ a d → solve 2 (λ a d → (((a :* d) :+ (:- (a :* d))) :* con (+ 1)) := (con (+ 0) :* (d :* d))) refl a d

  -- constant fraction a/1 minus −a/1 is (a+a)/1
  ⊟-fr : ∀ a → fr a ⊟ fr (- a) ≈ fr (a + a)
  ⊟-fr a = go a
    where
    go : ∀ a → (a * 1# + - ((- a) * 1#)) * 1# ≡ (a + a) * (1# * 1#)
    go = λ a → solve 1 (λ a → (((a :* con (+ 1)) :+ (:- ((:- a) :* con (+ 1)))) :* con (+ 1)) := ((a :+ a) :* (con (+ 1) :* con (+ 1)))) refl a

open Fractions public
