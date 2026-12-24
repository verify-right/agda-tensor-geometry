{-# OPTIONS --safe --without-K #-}
-- Sign of the projection of a chord of the unit circle, over an ordered domain K.
--
-- For unit vectors p, q and any vector a, with c = ⟨p,q⟩ and × the planar cross product,
--
--   (1 + c) ⟨q − p, a⟩ = (p × q) ((p + q) × a)           (chord-identity)
--
-- (the chord q − p is perpendicular to p + q, and (1 + c)(q − p) = (p × q)(p + q)^⊥).
-- Hence, when q ≠ −p (so 1 + c > 0) and p × q ≥ 0, the sign of ⟨q − p, a⟩ is the sign of
-- (p + q) × a = p × a + q × a.  This is the algebraic form of the cosine being monotone on a
-- half circle, and gives the unimodality of the chain ⟨a_j, a_i⟩ of sorted unit vectors
-- without angles, divisions or square roots.
open import Arithmetic.OrderedDomain using (OrderedDomain; module Lemmas)
module Arithmetic.UnitChord (K : OrderedDomain) where

open OrderedDomain K
open Lemmas K
open S using (solve; _:+_; _:*_; :-_; _:=_; con)
open import Data.Empty using (⊥-elim)
open import Data.Integer.Base using (+_)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong; cong₂)

V : Set
V = Carrier × Carrier

dotV crossV : V → V → Carrier
dotV (u₁ , u₂) (x₁ , x₂) = u₁ * x₁ + u₂ * x₂
crossV (x₁ , x₂) (y₁ , y₂) = x₁ * y₂ + - (x₂ * y₁)

negV : V → V
negV (x₁ , x₂) = - x₁ , - x₂

addV subV : V → V → V
addV (x₁ , x₂) (y₁ , y₂) = x₁ + y₁ , x₂ + y₂
subV (x₁ , x₂) (y₁ , y₂) = x₁ + - y₁ , x₂ + - y₂   -- subV q p = q − p

Unit : V → Set
Unit v = dotV v v ≡ 1#

------------------------------------------------------------------------
-- Algebraic identities

private
  chord-id′ : ∀ p q a → (1# + dotV p q) * dotV (subV q p) a ≡
    crossV p q * crossV (addV p q) a + ((dotV q q + - 1#) * dotV p a + - ((dotV p p + - 1#) * dotV q a))
  chord-id′ (p₁ , p₂) (q₁ , q₂) (a₁ , a₂) =
    solve 6 (λ p₁ p₂ q₁ q₂ a₁ a₂ →
      ((con (+ 1) :+ ((p₁ :* q₁) :+ (p₂ :* q₂))) :* (((q₁ :+ :- p₁) :* a₁) :+ ((q₂ :+ :- p₂) :* a₂))) :=
      (((p₁ :* q₂ :+ :- (p₂ :* q₁)) :* ((p₁ :+ q₁) :* a₂ :+ :- ((p₂ :+ q₂) :* a₁))) :+
       ((((q₁ :* q₁ :+ q₂ :* q₂) :+ :- (con (+ 1))) :* (p₁ :* a₁ :+ p₂ :* a₂)) :+
        :- (((p₁ :* p₁ :+ p₂ :* p₂) :+ :- (con (+ 1))) :* (q₁ :* a₁ :+ q₂ :* a₂)))))
      refl p₁ p₂ q₁ q₂ a₁ a₂

  unit0 : ∀ {p} → Unit p → dotV p p + - 1# ≡ 0#
  unit0 u = trans (cong (_+ - 1#) u) (+-inverseʳ 1#)


-- (1 + ⟨p,q⟩) ⟨q − p, a⟩ = (p × q) ((p + q) × a) for unit p, q.
chord-identity : ∀ {p q} → Unit p → Unit q → ∀ a →
  (1# + dotV p q) * dotV (subV q p) a ≡ crossV p q * crossV (addV p q) a
chord-identity {p} {q} up uq a =
  trans (chord-id′ p q a)
    (trans (cong (λ t → crossV p q * crossV (addV p q) a + t)
             (cong₂ (λ s t → s + - t)
               (trans (cong (_* dotV p a) (unit0 uq)) (*-zeroˡ _))
               (trans (cong (_* dotV q a) (unit0 up)) (*-zeroˡ _))))
      (trans (cong (λ t → crossV p q * crossV (addV p q) a + t) (+-inverseʳ 0#)) (+-identityʳ _)))

------------------------------------------------------------------------
-- Order facts

private
  neg0 : - 0# ≡ 0#
  neg0 = trans (sym (+-identityˡ (- 0#))) (+-inverseʳ 0#)

  sum0⇒neg : ∀ {a b} → a + b ≡ 0# → b ≡ - a
  sum0⇒neg {a} {b} e = trans (solve 2 (λ a b → b := ((a :+ b) :+ (:- a))) refl a b)
                             (trans (cong (_+ - a) e) (+-identityˡ (- a)))

  sq-sum-zero : ∀ x y → x * x + y * y ≡ 0# → x ≡ 0#
  sq-sum-zero x y e with no-zero-divisors {x} {x} (≤-antisym x²≤0 (square≥0 x))
    where
    x²≤0 : x * x ≤ 0#
    x²≤0 = ≤-trans (≤-trans (≤-reflexive (sym (+-identityʳ (x * x)))) (+-monoʳ-≤ (x * x) (square≥0 y))) (≤-reflexive e)
  ... | inj₁ h = h
  ... | inj₂ h = h

  -- a nonnegative multiple of a nonzero k transfers its sign
  pos-cancel : ∀ {k x} → 0# ≤ k → k ≢ 0# → 0# ≤ k * x → 0# ≤ x
  pos-cancel {k} {x} 0≤k k≢0 h with ≤-total 0# x
  ... | inj₁ ok = ok
  ... | inj₂ x≤0 with no-zero-divisors {k} {x} (≤-antisym kx≤0 h)
    where
    0≤-x : 0# ≤ - x
    0≤-x = neg-nonneg x≤0
    kx≤0 : k * x ≤ 0#
    kx≤0 = ≤0 (≤-trans (mul⁺ 0≤k 0≤-x) (≤-reflexive (solve 2 (λ k x → (k :* (:- x)) := (:- (k :* x))) refl k x)))
  ...   | inj₁ k0 = ⊥-elim (k≢0 k0)
  ...   | inj₂ x0 = ≤-reflexive (sym x0)

  neg-cancel : ∀ {k x} → 0# ≤ k → k ≢ 0# → k * x ≤ 0# → x ≤ 0#
  neg-cancel {k} {x} 0≤k k≢0 h = ≤0 (pos-cancel 0≤k k≢0 (≤-trans (neg-nonneg h) (≤-reflexive (solve 2 (λ k x → (:- (k :* x)) := (k :* (:- x))) refl k x))))

  cross-add : ∀ p q a → crossV (addV p q) a ≡ crossV p a + crossV q a
  cross-add (p₁ , p₂) (q₁ , q₂) (a₁ , a₂) =
    solve 6 (λ p₁ p₂ q₁ q₂ a₁ a₂ → ((p₁ :+ q₁) :* a₂ :+ :- ((p₂ :+ q₂) :* a₁)) :=
      ((p₁ :* a₂ :+ :- (p₂ :* a₁)) :+ (q₁ :* a₂ :+ :- (q₂ :* a₁)))) refl p₁ p₂ q₁ q₂ a₁ a₂

  norm-sum : ∀ p q → dotV (addV p q) (addV p q) ≡ (dotV p p + dotV q q) + (dotV p q + dotV p q)
  norm-sum (p₁ , p₂) (q₁ , q₂) =
    solve 4 (λ p₁ p₂ q₁ q₂ → ((p₁ :+ q₁) :* (p₁ :+ q₁) :+ (p₂ :+ q₂) :* (p₂ :+ q₂)) :=
      (((p₁ :* p₁ :+ p₂ :* p₂) :+ (q₁ :* q₁ :+ q₂ :* q₂)) :+ ((p₁ :* q₁ :+ p₂ :* q₂) :+ (p₁ :* q₁ :+ p₂ :* q₂)))) refl p₁ p₂ q₁ q₂

  0≤norm : ∀ m → 0# ≤ dotV m m
  0≤norm (m₁ , m₂) = add⁺ (square≥0 m₁) (square≥0 m₂)

  -- k = 1 + ⟨p,q⟩ satisfies k + k = |p + q|².
  k+k : ∀ {p q} → Unit p → Unit q → (1# + dotV p q) + (1# + dotV p q) ≡ dotV (addV p q) (addV p q)
  k+k {p} {q} up uq = trans
    (solve 2 (λ a c → ((a :+ c) :+ (a :+ c)) := ((a :+ a) :+ (c :+ c))) refl 1# (dotV p q))
    (sym (trans (norm-sum p q) (cong₂ (λ s t → (s + t) + (dotV p q + dotV p q)) up uq)))

  0≤k : ∀ {p q} → Unit p → Unit q → 0# ≤ 1# + dotV p q
  0≤k {p} {q} up uq with ≤-total 0# (1# + dotV p q)
  ... | inj₁ ok = ok
  ... | inj₂ k≤0 = ≤-trans (neg-nonneg k≤0) (≤-reflexive (sym (sum0⇒neg {k} {k} kk0)))
    where
    k = 1# + dotV p q
    kk0 : k + k ≡ 0#
    kk0 = ≤-antisym (≤-trans (+-mono-≤ k≤0 k≤0) (≤-reflexive (+-identityˡ 0#))) (≤-trans (0≤norm (addV p q)) (≤-reflexive (sym (k+k up uq))))

  k≢0 : ∀ {p q} → Unit p → Unit q → q ≢ negV p → 1# + dotV p q ≢ 0#
  k≢0 {p₁ , p₂} {q₁ , q₂} up uq nq k0 = nq (cong₂ _,_ (sum0⇒neg (sq-sum-zero _ _ n0)) (sum0⇒neg (sq-sum-zero (p₂ + q₂) (p₁ + q₁) (trans (+-comm _ _) n0))))
    where
    n0 : dotV (addV (p₁ , p₂) (q₁ , q₂)) (addV (p₁ , p₂) (q₁ , q₂)) ≡ 0#
    n0 = trans (sym (k+k up uq)) (trans (cong₂ _+_ k0 k0) (+-identityˡ 0#))

-- Sign of the chord projection.
chord-sign⁺ : ∀ {p q} → Unit p → Unit q → q ≢ negV p → ∀ {a} →
  0# ≤ crossV p q → 0# ≤ crossV (addV p q) a → 0# ≤ dotV (subV q p) a
chord-sign⁺ {p} {q} up uq nq {a} c0 s0 =
  pos-cancel (0≤k up uq) (k≢0 up uq nq) (≤-trans (mul⁺ c0 s0) (≤-reflexive (sym (chord-identity up uq a))))

chord-sign⁻ : ∀ {p q} → Unit p → Unit q → q ≢ negV p → ∀ {a} →
  0# ≤ crossV p q → crossV (addV p q) a ≤ 0# → dotV (subV q p) a ≤ 0#
chord-sign⁻ {p} {q} up uq nq {a} c0 s0 =
  neg-cancel (0≤k up uq) (k≢0 up uq nq)
    (≤-trans (≤-reflexive (chord-identity up uq a)) (mulnp c0 s0))
  where
  mulnp : ∀ {x y} → 0# ≤ x → y ≤ 0# → x * y ≤ 0#
  mulnp {x} {y} hx hy = ≤0 (≤-trans (mul⁺ hx (neg-nonneg hy)) (≤-reflexive (solve 2 (λ x y → (x :* (:- y)) := (:- (x :* y))) refl x y)))
