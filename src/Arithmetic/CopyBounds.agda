{-# OPTIONS --safe --without-K #-}
-- Finite ranges for the three interpolations in Eto, Lemma A.3.
-- https://hexagonmath.org/pdf/2612.04265v1#page=43
open import Data.Nat.Base as Nat using (ℕ; zero; suc; s≤s)
module Arithmetic.CopyBounds (n : ℕ) where

open import Arithmetic.CopyWeights n
open import Data.Integer.Base using (ℤ; +_; _+_; _-_; _*_; _≤_; +≤+; ∣_∣)
import Data.Integer.Properties as Z
import Data.Nat.Properties as N
open import Data.Fin.Base using (Fin; toℕ)
open import Data.Fin.Properties using (toℕ<n)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (inj₁; inj₂)
open import Data.Unit.Base using (tt)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; subst)
open import Arithmetic.IntegerRational using (square-nonneg)
import Data.Rational.Properties as Q
open import Arithmetic.LevelRestriction Q.+-*-commutativeRing using (total)

Range : ℕ → ℤ → Set
Range d z = (+ 0 ≤ z) × (z ≤ + d)

private
  plus : ∀ {d e x y} → Range d x → Range e y → Range (d Nat.+ e) (x + y)
  plus {d} {e} (a , b) (c , f) = Z.+-mono-≤ a c ,
    Z.≤-trans (Z.+-mono-≤ b f) (Z.≤-reflexive (sym (Z.pos-+ d e)))

  digit : ∀ i → Range n (letter i)
  digit i = +≤+ Nat.z≤n , +≤+ (N.≤-pred (toℕ<n i))

  complement : ∀ i → Range n (+ n - letter i)
  complement i = Z.i≤j⇒0≤j-i (proj₂ (digit i)) , Z.i-j≤i (+ n) (letter i)

  repeated : ∀ l i → Range (l Nat.* n) (+ l * letter i)
  repeated l i = subst (Range (l Nat.* n)) (Z.pos-* l (toℕ i))
    (+≤+ Nat.z≤n , +≤+ (N.*-monoʳ-≤ l (N.≤-pred (toℕ<n i))))

  rest : ∀ l x → Range (l Nat.* n) (total (uniform l (λ b → + n - v b)) x)
  rest zero tt = Z.≤-refl , Z.≤-refl
  rest (suc l) (a , x) = plus (complement (proj₂ (Data.Fin.Base.remQuot {q} q a))) (rest l x)

width : ℕ → ℕ
width l = centre l Nat.+ centre l

first-bound : ∀ l g a x → Range (width l) (total (first l) (g , a , x))
first-bound l g a x = subst (λ d → Range d (total (first l) (g , a , x)))
  (arrange n (l Nat.* n)) (plus (digit g) (plus
    (plus (complement (proj₁ ij)) (repeated l (proj₂ ij))) (rest l x)))
  where
  ij = Data.Fin.Base.remQuot {q} q a
  arrange : ∀ a b → a Nat.+ (a Nat.+ b Nat.+ b) ≡ (a Nat.+ b) Nat.+ (a Nat.+ b)
  arrange a b = trans (cong (a Nat.+_) (N.+-comm (a Nat.+ b) b)) (sym (N.+-assoc a b _))

cap : ℕ
cap = (n Nat.+ n) Nat.* (n Nat.+ n)

square-bound : ∀ i j → Range cap (square (letter i - letter j))
square-bound i j = square-nonneg d , Z.≤-trans
  (Z.≤-reflexive (sym (Z.0≤i⇒+∣i∣≡i (square-nonneg d))))
  (+≤+ (N.≤-trans (N.≤-reflexive (Z.abs-* d d)) (N.*-mono-≤ bound bound)))
  where
  d = letter i - letter j
  bound : ∣ d ∣ Nat.≤ n Nat.+ n
  bound = N.≤-trans (Z.∣i-j∣≤∣i∣+∣j∣ (letter i) (letter j))
    (N.+-mono-≤ (N.≤-pred (toℕ<n i)) (N.≤-pred (toℕ<n j)))

spread-bound : ∀ l i x → Range (l Nat.* cap) (spread l (letter i) x)
spread-bound zero i tt = Z.≤-refl , Z.≤-refl
spread-bound (suc l) i (b , x) =
  plus (square-bound (proj₂ (Data.Fin.Base.remQuot {q} q b)) i) (spread-bound l i x)

square-zero : ∀ a → square a ≡ + 0 → a ≡ + 0
square-zero a e with Z.i*j≡0⇒i≡0∨j≡0 a e
... | inj₁ p = p
... | inj₂ p = p

spread-zero : ∀ l i x → spread l (letter i) x ≡ + 0 → Same l v (letter i) x
spread-zero zero i tt e = tt
spread-zero (suc l) i (b , x) e =
  Z.i-j≡0⇒i≡j _ _ (square-zero d (Z.≤-antisym
    (Z.≤-trans (Z.≤-reflexive (sym (Z.+-identityʳ _))) (Z.≤-trans (Z.+-monoʳ-≤ (square d) nn) end))
    (square-nonneg d))) ,
  spread-zero l i x (Z.≤-antisym
    (Z.≤-trans (Z.≤-reflexive (sym (Z.+-identityˡ _))) (Z.≤-trans (Z.+-monoˡ-≤ (spread l (letter i) x) (square-nonneg d)) end)) nn)
  where
  d = v b - letter i
  nn = proj₁ (spread-bound l i x)
  end = Z.≤-reflexive e
