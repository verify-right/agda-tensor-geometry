{-# OPTIONS --safe --without-K #-}
-- A sum of two coefficient vectors has the lower weight whenever
-- the two finite weights cannot coincide. Both may be infinite.
open import Data.Nat.Base using (ℕ; suc)
open import Data.Nat.Primality using (Prime)
module Arithmetic.RamifiedSum (q : ℕ) (prime : Prime (suc (suc q))) (k : ℕ) where

open import Arithmetic.RamifiedWeight q prime k
open import NumberTheory.IntegerValuation q using (_+∞_; ℕ∞; _⊓∞_; _≤∞_; v∞; v∞-ultrametric; v∞-mul)
open import Data.Maybe.Base using (just; nothing)
open import Data.Unit.Base using (tt)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Nat.Base using (_⊓_; _<_; _≤_; s≤s)
import Data.Nat.Properties as N
open import Data.Integer.Base using (ℤ; _+_; -_; -1ℤ)
import Data.Integer.Properties as Z
open import Data.Vec.Base using (Vec; []; _∷_; zipWith; map)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst₂)
open import Relation.Binary.Definitions using (tri<; tri≈; tri>)

Apart : ℕ∞ → ℕ∞ → Set
Apart x y = ∀ i → x ≡ just i → y ≡ just i → ⊥

private
  below : ∀ a b c → c ≤∞ a → c ≤∞ b → c ≤∞ (a ⊓∞ b)
  below nothing b c h j = j
  below (just a) nothing c h j = h
  below (just a) (just b) (just c) h j = N.⊓-glb h j

  chain : ∀ a b c → a ≤∞ b → b ≤∞ c → a ≤∞ c
  chain a b nothing h j = tt
  chain (just a) (just b) (just c) h j = N.≤-trans h j

  left : ∀ a b → (a ⊓∞ b) ≤∞ a
  left nothing b = tt
  left (just a) nothing = N.≤-refl
  left (just a) (just b) = N.m⊓n≤m a b

  right : ∀ a b → (a ⊓∞ b) ≤∞ b
  right nothing nothing = tt
  right nothing (just b) = N.≤-refl
  right (just a) nothing = tt
  right (just a) (just b) = N.m⊓n≤n a b

  coeff : ∀ x y z → (x ⊓∞ y) ≤∞ z →
    (scale 0 x ⊓∞ scale 0 y) ≤∞ scale 0 z
  coeff x y nothing h = tt
  coeff nothing (just y) (just z) h = N.*-monoˡ-≤ b h
  coeff (just x) nothing (just z) h = N.*-monoˡ-≤ b h
  coeff (just x) (just y) (just z) h = N.≤-trans
    (N.≤-reflexive (sym (N.*-distribʳ-⊓ b x y))) (N.*-monoˡ-≤ b h)

  tail : ∀ x y z → (x ⊓∞ y) ≤∞ z → (up x ⊓∞ up y) ≤∞ up z
  tail x y nothing h = tt
  tail nothing (just y) (just z) h = s≤s h
  tail (just x) nothing (just z) h = s≤s h
  tail (just x) (just y) (just z) h = s≤s h

  pair : ∀ a c d e x y → (a ⊓∞ d) ≤∞ x → (c ⊓∞ e) ≤∞ y →
    ((a ⊓∞ c) ⊓∞ (d ⊓∞ e)) ≤∞ (x ⊓∞ y)
  pair a c d e x y h j = below x y w
    (chain w (a ⊓∞ d) x (below a d w (chain w l a wl (left a c)) (chain w r d wr (left d e))) h)
    (chain w (c ⊓∞ e) y (below c e w (chain w l c wl (right a c)) (chain w r e wr (right d e))) j)
    where
    l = a ⊓∞ c
    r = d ⊓∞ e
    w = l ⊓∞ r
    wl = left l r
    wr = right l r

_⊞_ : ∀ {n} → Vec ℤ n → Vec ℤ n → Vec ℤ n
_⊞_ = zipWith _+_

ultrametric : ∀ {n} (x y : Vec ℤ n) → (weight x ⊓∞ weight y) ≤∞ weight (x ⊞ y)
ultrametric [] [] = tt
ultrametric (x ∷ xs) (y ∷ ys) = pair
  (scale 0 (v∞ x)) (up (weight xs)) (scale 0 (v∞ y)) (up (weight ys))
  (scale 0 (v∞ (x + y))) (up (weight (xs ⊞ ys)))
  (coeff (v∞ x) (v∞ y) (v∞ (x + y)) (v∞-ultrametric x y))
  (tail (weight xs) (weight ys) (weight (xs ⊞ ys)) (ultrametric xs ys))

private
  lower : ∀ x y z → x < y → x ⊓ y ≤ z → z ⊓ y ≤ x → z ≡ x
  lower x y z lt h j = N.≤-antisym (N.≮⇒≥ λ l → N.≤⇒≯ j (N.⊓-glb l lt))
    (N.≤-trans (N.≤-reflexive (sym (N.m≤n⇒m⊓n≡m (N.<⇒≤ lt)))) h)

  exact : ∀ a b c → Apart a b → (a ⊓∞ b) ≤∞ c → (c ⊓∞ b) ≤∞ a → (c ⊓∞ a) ≤∞ b → c ≡ a ⊓∞ b
  exact nothing nothing nothing ap h i j = refl
  exact nothing (just b) (just c) ap h i j = cong just (N.≤-antisym j h)
  exact (just a) nothing (just c) ap h i j = cong just (N.≤-antisym i h)
  exact (just a) (just b) nothing ap h i j = ⊥-elim (ap a refl (cong just (N.≤-antisym i j)))
  exact (just a) (just b) (just c) ap h i j with N.<-cmp a b
  ... | tri< lt _ _ = cong just (trans (lower a b c lt h i) (sym (N.m≤n⇒m⊓n≡m (N.<⇒≤ lt))))
  ... | tri≈ _ refl _ = ⊥-elim (ap a refl refl)
  ... | tri> _ _ gt = cong just (trans (lower b a c gt (N.≤-trans (N.≤-reflexive (N.⊓-comm b a)) h) j)
    (sym (N.m≥n⇒m⊓n≡n (N.<⇒≤ gt))))

  negate : ∀ {n} (xs : Vec ℤ n) → weight (map -_ xs) ≡ weight xs
  negate [] = refl
  negate (x ∷ xs) = cong₂ _⊓∞_ (cong (scale 0) (neg x)) (cong up (negate xs))
    where
    neg : ∀ x → v∞ (- x) ≡ v∞ x
    neg x = trans (cong v∞ (sym (Z.-1*i≡-i x))) (trans (v∞-mul prime -1ℤ x) (done (v∞ x)))
      where
      done : ∀ v → (v∞ -1ℤ +∞ v) ≡ v
      done nothing = refl
      done (just n) = refl

  recover : ∀ {n} (xs ys : Vec ℤ n) → (xs ⊞ ys) ⊞ map -_ ys ≡ xs
  recover [] [] = refl
  recover (x ∷ xs) (y ∷ ys) rewrite recover xs ys | Z.+-assoc x y (- y) | Z.+-inverseʳ y | Z.+-identityʳ x = refl

  reverse-bound : ∀ {n} (xs ys : Vec ℤ n) → (weight (xs ⊞ ys) ⊓∞ weight ys) ≤∞ weight xs
  reverse-bound xs ys = subst₂ _≤∞_ (cong (weight (xs ⊞ ys) ⊓∞_) (negate ys))
    (cong weight (recover xs ys)) (ultrametric (xs ⊞ ys) (map -_ ys))

  swap : ∀ {n} (xs ys : Vec ℤ n) → xs ⊞ ys ≡ ys ⊞ xs
  swap [] [] = refl
  swap (x ∷ xs) (y ∷ ys) rewrite Z.+-comm x y | swap xs ys = refl

sum-weight : ∀ {n} (x y : Vec ℤ n) → Apart (weight x) (weight y) → weight (x ⊞ y) ≡ weight x ⊓∞ weight y
sum-weight x y ap = exact (weight x) (weight y) (weight (x ⊞ y)) ap
  (ultrametric x y) (reverse-bound x y)
  (subst₂ _≤∞_ (cong (λ w → weight w ⊓∞ weight x) (swap y x)) refl (reverse-bound y x))
