{-# OPTIONS --safe --without-K #-}
-- Logarithms of positive rationals without logarithms: the multiplicative group ℚ>0 written additively.
--
-- A pair (a , b) stands for the positive rational (a+1)/(b+1). The group law is the product
-- (a+1)/(b+1) · (c+1)/(d+1), so `log (m · n) = log m ∙ log n`. The order is the integer comparison of
-- cross products
--     (a , b) ≤ (c , d)   iff   (a+1)·(d+1) ≤ (c+1)·(b+1),
-- i.e. p/q ≤ p′/q′ iff p·q′ ≤ p′·q. Equality is the same comparison in both directions, so the carrier is
-- a setoid (no normal form is needed). The order is translation invariant, the monoid is cancellative, and
-- the Archimedean property `Arch` of `Arithmetic.LinearOverhead` is reduced to `Arithmetic.ProductCarrier.arch`
-- (the same property for the positive integers under ×), by clearing denominators.
--
-- This carrier is the Grothendieck group of `Arithmetic.ProductCarrier`; it is isomorphic to the free abelian
-- group on the primes (unique factorisation), which is not needed here. Exports: `M`, `_≤_`, `isPO`,
-- `∙-mono`, `cancelˡ`, `Arch` — the monoid, order and hypotheses of `Arithmetic.Preflat.Over`.
module Arithmetic.PositiveRationalLog where

open import Algebra.Bundles using (CommutativeMonoid)
import Data.Nat.Base as ℕ
open ℕ using (ℕ; zero; suc; _+_; _*_; z≤n; s≤s; NonZero)
import Data.Nat.Properties as N
open import Data.Nat.Solver using (module +-*-Solver)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Relation.Binary.Structures using (IsPartialOrder; IsPreorder; IsEquivalence)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst; subst₂)
open +-*-Solver using (solve; _:+_; _:*_; con; _:=_)
import Arithmetic.ProductCarrier as P
open P using (shift)

-- (a , b) is (a+1)/(b+1).
ℚ⁺ : Set
ℚ⁺ = ℕ × ℕ

num den : ℚ⁺ → ℕ
num x = suc (proj₁ x)
den x = suc (proj₂ x)

infixl 7 _∙_
infix 4 _≤_ _≈_

_∙_ : ℚ⁺ → ℚ⁺ → ℚ⁺
(a , b) ∙ (c , d) = a P.∙ c , b P.∙ d

ε : ℚ⁺
ε = 0 , 0

_≤_ : ℚ⁺ → ℚ⁺ → Set
x ≤ y = num x * den y ℕ.≤ num y * den x

_≈_ : ℚ⁺ → ℚ⁺ → Set
x ≈ y = num x * den y ≡ num y * den x

num-∙ : ∀ x y → num (x ∙ y) ≡ num x * num y
num-∙ (a , b) (c , d) = shift a c

den-∙ : ∀ x y → den (x ∙ y) ≡ den x * den y
den-∙ (a , b) (c , d) = shift b d

------------------------------------------------------------------------
-- Preorder, order, equality.

≤-refl : ∀ {x} → x ≤ x
≤-refl {x} = N.≤-refl

≤-trans : ∀ {x y z} → x ≤ y → y ≤ z → x ≤ z
≤-trans {x} {y} {z} xy yz = N.*-cancelˡ-≤ (num y * den y)
  (N.≤-trans {(num y * den y) * (num x * den z)} {(num x * den y) * (num y * den z)} {(num y * den y) * (num z * den x)}
    (N.≤-reflexive e₁)
  (N.≤-trans {(num x * den y) * (num y * den z)} {(num y * den x) * (num z * den y)} {(num y * den y) * (num z * den x)}
    (N.*-mono-≤ {num x * den y} {num y * den x} {num y * den z} {num z * den y} xy yz)
    (N.≤-reflexive e₂)))
  where
  instance _ = N.m*n≢0 (num y) (den y)
  e₁ : (num y * den y) * (num x * den z) ≡ (num x * den y) * (num y * den z)
  e₁ = solve 4 (λ ny dy nx dz → (ny :* dy) :* (nx :* dz) := (nx :* dy) :* (ny :* dz)) refl (num y) (den y) (num x) (den z)
  e₂ : (num y * den x) * (num z * den y) ≡ (num y * den y) * (num z * den x)
  e₂ = solve 5 (λ ny dx nz dy _ → (ny :* dx) :* (nz :* dy) := (ny :* dy) :* (nz :* dx)) refl (num y) (den x) (num z) (den y) 0

≤-antisym : ∀ {x y} → x ≤ y → y ≤ x → x ≈ y
≤-antisym {x} {y} = N.≤-antisym {num x * den y} {num y * den x}

≈-refl : ∀ {x} → x ≈ x
≈-refl {x} = refl {x = num x * den x}

≈-sym : ∀ {x y} → x ≈ y → y ≈ x
≈-sym {x} {y} e = sym {x = num x * den y} {y = num y * den x} e

≈⇒≤ : ∀ {x y} → x ≈ y → x ≤ y
≈⇒≤ {x} {y} e = N.≤-reflexive {num x * den y} {num y * den x} e

≈⇒≥ : ∀ {x y} → x ≈ y → y ≤ x
≈⇒≥ {x} {y} e = N.≤-reflexive {num y * den x} {num x * den y} (sym e)

≈-trans : ∀ {x y z} → x ≈ y → y ≈ z → x ≈ z
≈-trans {x} {y} {z} xy yz = ≤-antisym {x} {z} (≤-trans {x} {y} {z} (≈⇒≤ {x} {y} xy) (≈⇒≤ {y} {z} yz))
  (≤-trans {z} {y} {x} (≈⇒≥ {y} {z} yz) (≈⇒≥ {x} {y} xy))

------------------------------------------------------------------------
-- Translation invariance and cancellation.

∙-mono : ∀ {x y u v} → x ≤ y → u ≤ v → x ∙ u ≤ y ∙ v
∙-mono {x} {y} {u} {v} xy uv = N.≤-trans (N.≤-reflexive (cong₂ _*_ (num-∙ x u) (den-∙ y v)))
  (N.≤-trans (N.≤-trans (N.≤-reflexive e₁) (N.*-mono-≤ xy uv)) (N.≤-reflexive e₂))
  where
  e₁ : (num x * num u) * (den y * den v) ≡ (num x * den y) * (num u * den v)
  e₁ = solve 4 (λ a b c d → (a :* b) :* (c :* d) := (a :* c) :* (b :* d)) refl (num x) (num u) (den y) (den v)
  e₂ : (num y * den x) * (num v * den u) ≡ num (y ∙ v) * den (x ∙ u) 
  e₂ = trans (solve 4 (λ a b c d → (a :* b) :* (c :* d) := (a :* c) :* (b :* d)) refl (num y) (den x) (num v) (den u))
         (sym (cong₂ _*_ (num-∙ y v) (den-∙ x u)))

∙-cong : ∀ {x y u v} → x ≈ y → u ≈ v → x ∙ u ≈ y ∙ v
∙-cong {x} {y} {u} {v} xy uv = ≤-antisym {x ∙ u} {y ∙ v}
  (∙-mono {x} {y} {u} {v} (≈⇒≤ {x} {y} xy) (≈⇒≤ {u} {v} uv))
  (∙-mono {y} {x} {v} {u} (≈⇒≥ {x} {y} xy) (≈⇒≥ {u} {v} uv))

-- Cancellation of a common factor in the order.
cancel-≤ˡ : ∀ {x y z} → x ∙ y ≤ x ∙ z → y ≤ z
cancel-≤ˡ {x} {y} {z} h = N.*-cancelˡ-≤ (num x * den x) (N.≤-trans (N.≤-reflexive e₁)
  (N.≤-trans h′ (N.≤-reflexive e₂)))
  where
  instance _ = N.m*n≢0 (num x) (den x)
  h′ : num (x ∙ y) * den (x ∙ z) ℕ.≤ num (x ∙ z) * den (x ∙ y)
  h′ = h
  e₁ : (num x * den x) * (num y * den z) ≡ num (x ∙ y) * den (x ∙ z)
  e₁ = trans (solve 4 (λ a b c d → (a :* b) :* (c :* d) := (a :* c) :* (b :* d)) refl (num x) (den x) (num y) (den z))
         (sym (cong₂ _*_ (num-∙ x y) (den-∙ x z)))
  e₂ : num (x ∙ z) * den (x ∙ y) ≡ (num x * den x) * (num z * den y)
  e₂ = trans (cong₂ _*_ (num-∙ x z) (den-∙ x y))
         (solve 4 (λ a b c d → (a :* c) :* (b :* d) := (a :* b) :* (c :* d)) refl (num x) (den x) (num z) (den y))

cancelˡ : ∀ {x y z} → x ∙ y ≈ x ∙ z → y ≈ z
cancelˡ {x} {y} {z} e = ≤-antisym {y} {z}
  (cancel-≤ˡ {x} {y} {z} (≈⇒≤ {x ∙ y} {x ∙ z} e))
  (cancel-≤ˡ {x} {z} {y} (≈⇒≥ {x ∙ y} {x ∙ z} e))

------------------------------------------------------------------------
-- The commutative monoid.

≡⇒≈ : ∀ {x y} → x ≡ y → x ≈ y
≡⇒≈ refl = refl

∙-assoc : ∀ x y z → (x ∙ y) ∙ z ≈ x ∙ (y ∙ z)
∙-assoc (a , b) (c , d) (e , f) = ≡⇒≈ {((a , b) ∙ (c , d)) ∙ (e , f)} {(a , b) ∙ ((c , d) ∙ (e , f))} (cong₂ _,_ (P.∙-assoc a c e) (P.∙-assoc b d f))

∙-comm : ∀ x y → x ∙ y ≈ y ∙ x
∙-comm (a , b) (c , d) = ≡⇒≈ {(a , b) ∙ (c , d)} {(c , d) ∙ (a , b)} (cong₂ _,_ (P.∙-comm a c) (P.∙-comm b d))

∙-identityˡ : ∀ x → ε ∙ x ≈ x
∙-identityˡ (a , b) = ≡⇒≈ {ε ∙ (a , b)} {(a , b)} (cong₂ _,_ (P.∙-identityˡ a) (P.∙-identityˡ b))

M : CommutativeMonoid _ _
M = record
  { Carrier = ℚ⁺ ; _≈_ = _≈_ ; _∙_ = _∙_ ; ε = ε
  ; isCommutativeMonoid = record
    { isMonoid = record
      { isSemigroup = record
        { isMagma = record
          { isEquivalence = record { refl = (λ {x} → ≈-refl {x}) ; sym = λ {x} {y} → ≈-sym {x} {y} ; trans = λ {x} {y} {z} → ≈-trans {x} {y} {z} }
          ; ∙-cong = λ {x} {y} {u} {v} → ∙-cong {x} {y} {u} {v} }
        ; assoc = ∙-assoc }
      ; identity = ∙-identityˡ , (λ x → ≈-trans {x ∙ ε} {ε ∙ x} {x} (∙-comm x ε) (∙-identityˡ x)) }
    ; comm = ∙-comm } }

isPO : IsPartialOrder _≈_ _≤_
isPO = record
  { isPreorder = record
    { isEquivalence = record { refl = (λ {x} → ≈-refl {x}) ; sym = λ {x} {y} → ≈-sym {x} {y} ; trans = λ {x} {y} {z} → ≈-trans {x} {y} {z} }
    ; reflexive = λ {x} {y} → ≈⇒≤ {x} {y} ; trans = λ {x} {y} {z} → ≤-trans {x} {y} {z} }
  ; antisym = λ {x} {y} → ≤-antisym {x} {y} }

------------------------------------------------------------------------
-- Inverses: the group ℚ>0.

inv : ℚ⁺ → ℚ⁺
inv (a , b) = b , a

inv-inverse : ∀ x → x ∙ inv x ≈ ε
inv-inverse (a , b) = trans (N.*-identityʳ _)
  (trans (cong suc (P.∙-comm a b)) (sym (N.*-identityˡ _)))

------------------------------------------------------------------------
-- The Archimedean property, by clearing denominators.

import Arithmetic.LinearOverhead M _≤_ (λ {x} {y} → ≈⇒≤ {x} {y}) (λ {x} {y} {z} → ≤-trans {x} {y} {z}) (λ {x} {y} {u} {v} → ∙-mono {x} {y} {u} {v}) as LO
open import Algebra.Properties.CommutativeMonoid.Mult M using () renaming (_×_ to _×ᴹ_)
open import Algebra.Properties.CommutativeMonoid.Mult P.M using () renaming (_×_ to _×ᴾ_; ×-distrib-+ to ×ᴾ-distrib)

×-comp : ∀ k x → k ×ᴹ x ≡ (k ×ᴾ proj₁ x , k ×ᴾ proj₂ x)
×-comp zero x = refl
×-comp (suc k) x = cong (x ∙_) (×-comp k x)

-- x ≤ y is the comparison a ∙ d ≤ c ∙ b in the shifted naturals of `ProductCarrier`.
≤-to : ∀ {a b c d} → a P.∙ d ℕ.≤ c P.∙ b → (a , b) ≤ (c , d)
≤-to {a} {b} {c} {d} h = N.≤-trans (N.≤-reflexive (sym (shift a d)))
  (N.≤-trans (s≤s h) (N.≤-reflexive (shift c b)))

≤-from : ∀ {a b c d} → (a , b) ≤ (c , d) → a P.∙ d ℕ.≤ c P.∙ b
≤-from {a} {b} {c} {d} h = ℕ.s≤s⁻¹ (N.≤-trans (N.≤-reflexive (shift a d))
  (N.≤-trans h (N.≤-reflexive (sym (shift c b)))))

private
  ×ᴾ-step : ∀ k a b c d e f → (k ×ᴾ a , k ×ᴾ b) ≤ (k ×ᴾ c P.∙ e , k ×ᴾ d P.∙ f) →
    k ×ᴾ (a P.∙ d) ℕ.≤ (k ×ᴾ (c P.∙ b)) P.∙ e
  ×ᴾ-step k a b c d e f h = N.≤-trans (N.≤-reflexive (×ᴾ-distrib a d k))
    (N.≤-trans (P.∙-mono {A} {A} {D} {D P.∙ f} N.≤-refl D≤)
    (N.≤-trans (≤-from {k ×ᴾ a} {k ×ᴾ b} {k ×ᴾ c P.∙ e} {k ×ᴾ d P.∙ f} h) (N.≤-reflexive (trans (trans (P.∙-assoc C e B)
      (cong (C P.∙_) (P.∙-comm e B))) (trans (sym (P.∙-assoc C B e))
      (cong (P._∙ e) (sym (×ᴾ-distrib c b k))))))))
    where
    A = k ×ᴾ a
    B = k ×ᴾ b
    C = k ×ᴾ c
    D = k ×ᴾ d
    D≤ : D ℕ.≤ D P.∙ f
    D≤ = N.≤-trans (N.≤-reflexive (sym (trans (P.∙-comm D 0) (P.∙-identityˡ D))))
      (P.∙-mono {D} {D} {0} {f} N.≤-refl z≤n)

Arch : LO.Archimedean
Arch (a , b) (c , d) (e , f) h = ≤-to {a} {b} {c} {d} (P.arch (a P.∙ d) (c P.∙ b) e bound)
  where
  bound : ∀ i → (suc i ×ᴾ (a P.∙ d)) ℕ.≤ ((suc i ×ᴾ (c P.∙ b)) P.∙ e)
  bound i = ×ᴾ-step (suc i) a b c d e f (≤-subst (h i))
    where
    k = suc i
    ≤-subst : (k ×ᴹ (a , b)) ≤ ((k ×ᴹ (c , d)) ∙ (e , f)) →
      (k ×ᴾ a , k ×ᴾ b) ≤ (k ×ᴾ c P.∙ e , k ×ᴾ d P.∙ f)
    ≤-subst q = subst (λ u → u ≤ (k ×ᴾ c P.∙ e , k ×ᴾ d P.∙ f)) (×-comp k (a , b))
      (subst (λ v → (k ×ᴹ (a , b)) ≤ (v ∙ (e , f))) (×-comp k (c , d)) q)
