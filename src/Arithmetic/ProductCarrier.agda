{-# OPTIONS --safe --without-K #-}
-- The multiplicative order of the positive naturals as a cost carrier.
--
-- A price with values in a multiplicative monoid avoids logarithms: the log of a rank r is the
-- element r itself under ×, and "sum of logs" is the product of ranks.  The carrier is ℕ with
-- n standing for the positive integer n + 1, so that the neutral element is 0 and every element
-- is cancellable:
--
--   x ∙ y = x + y + x·y     (suc (x ∙ y) = suc x · suc y, `shift`),
--   ι n   = n ∸ 1           (ι (m · n) = ι m ∙ ι n for m, n ≥ 1, `ι-∙`).
--
-- The signature of the placed value chain, `Arithmetic.SquarePlacedValue`, asks of a carrier:
--   `antisym`, `∙-mono`          order laws;
--   `cancel`                      a ∙ d ≤ b ∙ d ⇒ a ≤ b (false in (ℕ, ·, ≤) at d = 0, which is why the shift is used);
--   `arch`                        Archimedean: (∀ i. (i+1)·a ≤ (i+1)·b ∙ d) ⇒ a ≤ b,
--                                 from (B+1)^k·B ≥ B^k·(B+k) (Bernoulli-type bound, `bernoulli`);
--   `charge c`, `charge-group`    m ↦ ι ((m+1)^c), a power charge: a constant number c of rank factors is paid
--                                 for a copy of the alphabet (Eto, Theorem 3.9 (mean-width law) for a price with
--                                 at most c rank factors);
--   `ι-split`, `ι-group`, `ι-mono`  the unit price ι q of one EPR pair of alphabet q is subadditive and monotone.
-- Order: the usual ≤ of ℕ.  Nothing about tensors is assumed.
module Arithmetic.ProductCarrier where

open import Algebra.Bundles using (CommutativeMonoid)
open import Algebra.Structures using (IsCommutativeMonoid; IsMonoid; IsSemigroup; IsMagma)
open import Data.Nat.Base using (NonZero; ℕ; zero; suc; _+_; _*_; _^_; _≤_; z≤n; s≤s; s≤s⁻¹; pred; _<_)
open import Relation.Nullary using (¬_)
open import Data.Nat.Properties
open import Data.Nat.Solver using (module +-*-Solver)
open import Data.Product.Base using (_,_)
open import Relation.Binary.PropositionalEquality
  using (_≡_; refl; sym; trans; cong; cong₂; subst; isEquivalence)
open +-*-Solver using (solve; _:+_; _:*_; con; _:=_)

infixl 7 _∙_
_∙_ : ℕ → ℕ → ℕ
x ∙ y = x + y + x * y

shift : ∀ x y → suc (x ∙ y) ≡ suc x * suc y
shift = solve 2 (λ x y → con 1 :+ (x :+ y :+ x :* y) := (con 1 :+ x) :* (con 1 :+ y)) refl

suc-inj : ∀ {x y} → suc x ≡ suc y → x ≡ y
suc-inj refl = refl

∙-comm : ∀ x y → x ∙ y ≡ y ∙ x
∙-comm x y = suc-inj (trans (shift x y) (trans (*-comm (suc x) (suc y)) (sym (shift y x))))

∙-assoc : ∀ x y z → (x ∙ y) ∙ z ≡ x ∙ (y ∙ z)
∙-assoc x y z = suc-inj
  (trans (shift (x ∙ y) z)
  (trans (cong (_* suc z) (shift x y))
  (trans (*-assoc (suc x) (suc y) (suc z))
  (trans (cong (suc x *_) (sym (shift y z))) (sym (shift x (y ∙ z)))))))

∙-identityˡ : ∀ x → 0 ∙ x ≡ x
∙-identityˡ x = suc-inj (trans (shift 0 x) (*-identityˡ (suc x)))

∙-cong : ∀ {x y u v} → x ≡ u → y ≡ v → x ∙ y ≡ u ∙ v
∙-cong = cong₂ _∙_

M : CommutativeMonoid _ _
M = record
  { Carrier = ℕ ; _≈_ = _≡_ ; _∙_ = _∙_ ; ε = 0
  ; isCommutativeMonoid = record
    { isMonoid = record
      { isSemigroup = record
        { isMagma = record { isEquivalence = isEquivalence ; ∙-cong = ∙-cong }
        ; assoc = ∙-assoc }
      ; identity = ∙-identityˡ , (λ x → trans (∙-comm x 0) (∙-identityˡ x)) }
    ; comm = ∙-comm } }

open import Algebra.Properties.CommutativeMonoid.Mult M using (_×_)

-- The order.
∙-mono : ∀ {x y u v} → x ≤ y → u ≤ v → x ∙ u ≤ y ∙ v
∙-mono {x} {y} {u} {v} xy uv = s≤s⁻¹
  (≤-trans (≤-reflexive (shift x u)) (≤-trans (*-mono-≤ (s≤s xy) (s≤s uv)) (≤-reflexive (sym (shift y v)))))

antisym : ∀ {x y} → x ≤ y → y ≤ x → x ≡ y
antisym = ≤-antisym

cancel : ∀ {a b d} → a ∙ d ≤ b ∙ d → a ≤ b
cancel {a} {b} {d} h = s≤s⁻¹ (*-cancelʳ-≤ (suc a) (suc b) (suc d)
  (≤-trans (≤-reflexive (sym (shift a d))) (≤-trans (s≤s h) (≤-reflexive (shift b d)))))

-- suc (k × x) = (suc x)^k.
×-power : ∀ k x → suc (k × x) ≡ suc x ^ k
×-power zero x = refl
×-power (suc k) x = trans (shift x (k × x)) (cong (suc x *_) (×-power k x))

-- Bernoulli-type bound: B^k · (B + k) ≤ B · (B + 1)^k.
bernoulli : ∀ B k → B ^ k * (B + k) ≤ B * suc B ^ k
bernoulli B zero = ≤-reflexive (trans (*-identityˡ (B + 0)) (trans (+-identityʳ B) (sym (*-identityʳ B))))
bernoulli B (suc k) = ≤-trans step (≤-trans (*-monoʳ-≤ (suc B) (bernoulli B k)) (≤-reflexive eq))
  where
  step : B * B ^ k * (B + suc k) ≤ suc B * (B ^ k * (B + k))
  step = ≤-trans (m≤m+n _ (B ^ k * k)) (≤-reflexive (sym (solve 3
    (λ b p k → (con 1 :+ b) :* (p :* (b :+ k)) := (b :* p) :* (b :+ (con 1 :+ k)) :+ p :* k)
    refl B (B ^ k) k)))
  eq : suc B * (B * suc B ^ k) ≡ B * (suc B * suc B ^ k)
  eq = solve 2 (λ b q → (con 1 :+ b) :* (b :* q) := b :* ((con 1 :+ b) :* q)) refl B (suc B ^ k)

-- Archimedean property: no positive gap survives arbitrarily many repetitions.
-- Archimedean : ∀ a b d → (∀ i → suc i × a ≤ (suc i × b) ∙ d) → a ≤ b
arch : ∀ a b d → (∀ i → (suc i × a) ≤ ((suc i × b) ∙ d)) → a ≤ b
arch a b d bound = ≮⇒≥ gap
  where
  B = suc b
  D = suc d
  k = B * D
  i = pred k
  k≡ : suc i ≡ k
  k≡ = suc-pred k
  X = B ^ k * (B * D)

  helper : ∀ j → (suc j × a) ≤ ((suc j × b) ∙ d) → suc a ^ suc j ≤ B ^ suc j * D
  helper j h = ≤-trans (≤-reflexive (sym (×-power (suc j) a)))
    (≤-trans (s≤s h) (≤-reflexive (trans (shift (suc j × b) d) (cong (_* D) (×-power (suc j) b)))))

  -- (a + 1)^k ≤ (b + 1)^k · (d + 1).
  hyp : suc a ^ k ≤ B ^ k * D
  hyp = subst (λ n → suc a ^ n ≤ B ^ n * D) k≡ (helper i (bound i))

  pos : 1 ≤ B ^ k * B
  pos = *-mono-≤ (m^n>0 B k) (s≤s z≤n) 

  gap : ¬ (b < a)
  gap lt = <-irrefl refl (≤-trans (+-monoˡ-≤ X pos) (≤-trans (≤-reflexive (sym split)) shrink))
    where
    split : B ^ k * (B + k) ≡ B ^ k * B + X
    split = solve 3 (λ p b d → p :* (b :+ b :* d) := p :* b :+ p :* (b :* d)) refl (B ^ k) B D
    swap : B * (B ^ k * D) ≡ X
    swap = solve 3 (λ p b d → b :* (p :* d) := p :* (b :* d)) refl (B ^ k) B D
    shrink : B ^ k * (B + k) ≤ X
    shrink = ≤-trans (bernoulli B k) (≤-trans (*-monoʳ-≤ B (^-monoˡ-≤ k (s≤s lt)))
      (≤-trans (*-monoʳ-≤ B hyp) (≤-reflexive swap)))

-- Unit price of a rank r ≥ 1: ι r stands for r.
ι : ℕ → ℕ
ι = pred

suc-ι : ∀ r .{{_ : NonZero r}} → suc (ι r) ≡ r
suc-ι r = suc-pred r

-- (m · n) − 1 = (m − 1) ∙ (n − 1): the unit price is multiplicative.
ι-∙ : ∀ m n .{{_ : NonZero m}} .{{_ : NonZero n}} → ι m ∙ ι n ≡ ι (m * n)
ι-∙ m n = suc-inj (trans (shift (ι m) (ι n))
  (trans (cong₂ _*_ (suc-ι m) (suc-ι n)) (sym (suc-ι (m * n)))))
  where instance _ = m*n≢0 m n

ι-mono : ∀ {m n} → m ≤ n → ι m ≤ ι n
ι-mono = pred-mono-≤

-- A charge of c rank factors for a copy of alphabet m + 1.
charge : ℕ → ℕ → ℕ
charge c m = ι (suc m ^ c)

-- charge c m + 1 = (m + 1)^c.
suc-charge : ∀ c m → suc (charge c m) ≡ suc m ^ c
suc-charge c m = suc-ι (suc m ^ c)
  where instance _ = m^n≢0 (suc m) c

-- Grouping: n + 1 ≤ (a + 1)(b + 1) gives charge n ≤ charge a ∙ charge b.
charge-group : ∀ c {n} a b → suc n ≤ suc a * suc b → charge c n ≤ charge c a ∙ charge c b
charge-group c {n} a b le = s≤s⁻¹
  (≤-trans (≤-reflexive (suc-charge c n))
  (≤-trans (^-monoˡ-≤ c le)
  (≤-trans (≤-reflexive (^-distribʳ-* c (suc a) (suc b)))
  (≤-reflexive (trans (cong₂ _*_ (sym (suc-charge c a)) (sym (suc-charge c b)))
    (sym (shift (charge c a) (charge c b))))))))

-- Grouping for the unit price ι (suc k) = k itself.
unit-group : ∀ {n} a b → suc n ≤ suc a * suc b → n ≤ a ∙ b
unit-group {n} a b le = s≤s⁻¹ (≤-trans le (≤-reflexive (sym (shift a b))))
