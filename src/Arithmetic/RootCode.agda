{-# OPTIONS --safe --without-K #-}
-- Root codes: exact evaluation of products and maxima of roots of naturals.
--
-- A code (A , k) denotes the positive real A^(1/(k+1)). Values such as √2
-- have no rational representative, but all operations needed by product
-- and maximum evaluators are exact on codes:
--   order          (A , k) ≤ (B , l)   iff   A^(l+1) ≤ B^(k+1)
--   multiplication (A , k) · (B , l)  =  (A^(l+1) · B^(k+1) , degree (k+1)(l+1))
--   maximum        the larger code under the decidable order.
-- The order is `Arithmetic.RationalPowerOrder.LogLE`. Multiplication is
-- monotone in both arguments and the maximum is a least upper bound, so
-- evaluating any expression built from leaves, products and maxima is
-- monotone in the leaves (`eval-mono`) and respects code equivalence
-- (`eval-cong`). Degree-zero codes are the naturals with their usual order
-- (`natural`). This replaces rational value tables by power comparisons.
module Arithmetic.RootCode where

open import Arithmetic.RationalPowerOrder using (LogLE; transLog; pow-≤-iff)
open import Data.Nat.Base using (ℕ; zero; suc; _+_; _*_; _^_; _≤_; z≤n; s≤s)
open import Data.Empty using (⊥-elim)
open import Function.Base using (_$_)
open import Data.Nat.Properties
open import Data.Nat.Tactic.RingSolver using (solve-∀)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Relation.Nullary.Decidable.Core using (Dec; yes; no)
open import Relation.Nullary.Negation.Core using (¬_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong; cong₂; sym; trans; subst)

Code : Set
Code = ℕ × ℕ

degree : Code → ℕ
degree (_ , k) = suc k

-- A record, so that both codes can be inferred from a proof.
record _≤c_ (x y : Code) : Set where
  constructor le
  field get : LogLE (proj₁ x) (degree x) (proj₁ y) (degree y)
open _≤c_ public

_≈c_ : Code → Code → Set
x ≈c y = (x ≤c y) × (y ≤c x)

infix 4 _≤c_ _≈c_
infixl 7 _·c_

_·c_ : Code → Code → Code
(A , k) ·c (B , l) = (A ^ suc l * B ^ suc k , l + k * suc l)

-- A natural number as a code of degree one.
nat : ℕ → Code
nat A = (A , 0)

------------------------------------------------------------------------
-- Order

≤c-refl : ∀ {x} → x ≤c x
≤c-refl = le ≤-refl

≤c-trans : ∀ {x y z} → x ≤c y → y ≤c z → x ≤c z
≤c-trans {A , k} {B , l} {C , m} (le h) (le g) = le (transLog {A} {B} {C} {suc k} {suc l} {suc m} h g)

≤c-total : ∀ x y → x ≤c y ⊎ y ≤c x
≤c-total (A , k) (B , l) with ≤-total (A ^ suc l) (B ^ suc k)
... | inj₁ h = inj₁ (le h)
... | inj₂ h = inj₂ (le h)

_≤c?_ : ∀ x y → Dec (x ≤c y)
(A , k) ≤c? (B , l) with A ^ suc l ≤? B ^ suc k
... | yes h = yes (le h)
... | no h = no (λ g → h (get g))

natural : ∀ {A B} → (nat A ≤c nat B → A ≤ B) × (A ≤ B → nat A ≤c nat B)
natural {A} {B} = (λ h → subst₂≤ (*-identityʳ A) (*-identityʳ B) (get h)) ,
                  (λ h → le (subst₂≤ (sym (*-identityʳ A)) (sym (*-identityʳ B)) h))
  where
  subst₂≤ : ∀ {a b c d} → a ≡ c → b ≡ d → a ≤ b → c ≤ d
  subst₂≤ refl refl h = h

------------------------------------------------------------------------
-- Maximum

maxc : Code → Code → Code
maxc x y with x ≤c? y
... | yes _ = y
... | no _ = x

maxc-left : ∀ x y → x ≤c maxc x y
maxc-left x y with x ≤c? y
... | yes h = h
... | no _ = ≤c-refl {x}

maxc-right : ∀ x y → y ≤c maxc x y
maxc-right x y with x ≤c? y
... | yes _ = ≤c-refl {y}
... | no h with ≤c-total x y
...   | inj₁ xy = ⊥-elim (h xy)
...   | inj₂ yx = yx

maxc-least : ∀ {x y z} → x ≤c z → y ≤c z → maxc x y ≤c z
maxc-least {x} {y} xz yz with x ≤c? y
... | yes _ = yz
... | no _ = xz

------------------------------------------------------------------------
-- Multiplication

private
  split : ∀ X Y p q r → (X ^ p * Y ^ q) ^ r ≡ X ^ (p * r) * Y ^ (q * r)
  split X Y p q r = trans (^-distribʳ-* r (X ^ p) (Y ^ q))
    (cong₂ _*_ (^-*-assoc X p r) (^-*-assoc Y q r))

  -- The core inequality: only the first factor changes.
  core : ∀ A A′ B a a′ b → A ^ a′ ≤ A′ ^ a →
    (A ^ b * B ^ a) ^ (a′ * b) ≤ (A′ ^ b * B ^ a′) ^ (a * b)
  core A A′ B a a′ b h = begin
    (A ^ b * B ^ a) ^ (a′ * b)      ≡⟨ split A B b a (a′ * b) ⟩
    A ^ (b * (a′ * b)) * B ^ (a * (a′ * b))
      ≡⟨ cong₂ _*_ (trans (cong (A ^_) (e₁ a′ b)) (sym (^-*-assoc A a′ (b * b))))
                   (cong (B ^_) (e₂ a a′ b)) ⟩
    (A ^ a′) ^ (b * b) * B ^ (a′ * (a * b))
      ≤⟨ *-monoˡ-≤ (B ^ (a′ * (a * b))) (^-monoˡ-≤ (b * b) h) ⟩
    (A′ ^ a) ^ (b * b) * B ^ (a′ * (a * b))
      ≡⟨ cong (_* B ^ (a′ * (a * b))) (trans (^-*-assoc A′ a (b * b)) (cong (A′ ^_) (e₃ a b))) ⟩
    A′ ^ (b * (a * b)) * B ^ (a′ * (a * b))  ≡⟨ sym (split A′ B b a′ (a * b)) ⟩
    (A′ ^ b * B ^ a′) ^ (a * b) ∎
    where
    open ≤-Reasoning
    e₁ : ∀ a′ b → b * (a′ * b) ≡ a′ * (b * b)
    e₁ = solve-∀
    e₂ : ∀ a a′ b → a * (a′ * b) ≡ a′ * (a * b)
    e₂ = solve-∀
    e₃ : ∀ a b → a * (b * b) ≡ b * (a * b)
    e₃ = solve-∀

·c-monoˡ : ∀ {x x′} y → x ≤c x′ → x ·c y ≤c x′ ·c y
·c-monoˡ {A , k} {A′ , k′} (B , l) (le h) = le (core A A′ B (suc k) (suc k′) (suc l) h)

·c-monoʳ : ∀ x {y y′} → y ≤c y′ → x ·c y ≤c x ·c y′
·c-monoʳ (A , k) {B , l} {B′ , l′} (le h) = le $ begin
  (A ^ b * B ^ a) ^ (a * b′)  ≡⟨ cong₂ _^_ (*-comm (A ^ b) (B ^ a)) (*-comm a b′) ⟩
  (B ^ a * A ^ b) ^ (b′ * a)  ≤⟨ core B B′ A b b′ a h ⟩
  (B′ ^ a * A ^ b′) ^ (b * a) ≡⟨ cong₂ _^_ (*-comm (B′ ^ a) (A ^ b′)) (*-comm b a) ⟩
  (A ^ b′ * B′ ^ a) ^ (a * b) ∎
  where
  open ≤-Reasoning
  a = suc k
  b = suc l
  b′ = suc l′

·c-mono : ∀ {x x′ y y′} → x ≤c x′ → y ≤c y′ → x ·c y ≤c x′ ·c y′
·c-mono {x} {x′} {y} {y′} h g = ≤c-trans {x ·c y} {x′ ·c y} {x′ ·c y′} (·c-monoˡ y h) (·c-monoʳ x′ g)

maxc-mono : ∀ {x x′ y y′} → x ≤c x′ → y ≤c y′ → maxc x y ≤c maxc x′ y′
maxc-mono {x} {x′} {y} {y′} h g = maxc-least {x} {y} {maxc x′ y′}
  (≤c-trans {x} {x′} {maxc x′ y′} h (maxc-left x′ y′))
  (≤c-trans {y} {y′} {maxc x′ y′} g (maxc-right x′ y′))

------------------------------------------------------------------------
-- Evaluation of product–maximum expressions

data Expr (n : ℕ) : Set where
  leaf : Fin n → Expr n
  const : Code → Expr n
  mul : Expr n → Expr n → Expr n
  max : Expr n → Expr n → Expr n

eval : ∀ {n} → (Fin n → Code) → Expr n → Code
eval ρ (leaf i) = ρ i
eval ρ (const c) = c
eval ρ (mul e f) = eval ρ e ·c eval ρ f
eval ρ (max e f) = maxc (eval ρ e) (eval ρ f)

eval-mono : ∀ {n} {ρ σ : Fin n → Code} → (∀ i → ρ i ≤c σ i) → ∀ e → eval ρ e ≤c eval σ e
eval-mono lt (leaf i) = lt i
eval-mono lt (const c) = ≤c-refl {c}
eval-mono lt (mul e f) = ·c-mono (eval-mono lt e) (eval-mono lt f)
eval-mono lt (max e f) = maxc-mono (eval-mono lt e) (eval-mono lt f)

eval-cong : ∀ {n} {ρ σ : Fin n → Code} → (∀ i → ρ i ≈c σ i) → ∀ e → eval ρ e ≈c eval σ e
eval-cong eq e = eval-mono (λ i → proj₁ (eq i)) e , eval-mono (λ i → proj₂ (eq i)) e

------------------------------------------------------------------------
-- Example: 1 ≤ √2 ≤ 2 and √2 · √2 ≈ 2.

private
  root2 : Code
  root2 = (2 , 1)

  root2-between : (nat 1 ≤c root2) × (root2 ≤c nat 2)
  root2-between = le (s≤s z≤n) , le (s≤s (s≤s z≤n))

  root2-square : (root2 ·c root2) ≈c nat 2
  root2-square = le ≤-refl , le ≤-refl
