{-# OPTIONS --safe --without-K #-}
-- Length-two p-typical Witt vectors over ℤ: integral addition and multiplication polynomials.
--
-- Ghost components of (x₀, x₁) are w₀ = x₀ and w₁ = x₀^p + p·x₁ (`ghost₁`). With the integral carry c of
-- `Arithmetic.WittCarryPrime` (p·c(a,b) = a^p + b^p − (a+b)^p) set
--     S₁ = x₁ + y₁ + c(x₀, y₀),    P₁ = x₀^p·y₁ + y₀^p·x₁ + p·x₁·y₁,
-- both with integer coefficients before any reduction mod p. Then
--     w₁(x₀+y₀, S₁) = w₁(x) + w₁(y)         (`ghost-sum`),
--     w₁(x₀·y₀, P₁) = w₁(x) · w₁(y)         (`ghost-prod`).
-- Reference: M. Hazewinkel, Witt vectors. Part 1, arXiv:0804.3888, §5 and §9. This proves the length-two
-- identities over ℤ; it does not establish the ring laws of W₂ over arbitrary rings.
open import Data.Nat.Base as ℕ using (ℕ; suc)
open import Data.Nat.Primality using (Prime)
module Arithmetic.WittLength2 (n : ℕ) (prime : Prime (suc n)) where

open import Data.Integer.Base using (ℤ; +_; _+_; _*_; _-_)
import Data.Integer.Properties as ZP
open import Relation.Binary.PropositionalEquality using (_≡_; refl; trans; sym; cong; cong₂)
open import Arithmetic.WittCarry using (_^_)
import Arithmetic.WittCarryPrime as WCP
import Polynomial.IntegerSolver ZP.+-*-commutativeRing as S
open S using (_:=_; _:+_; _:*_; _:-_)

module WC where
  carry = WCP.carry n prime
  carry-eq = WCP.carry-eq n prime

p : ℕ
p = suc n

ghost₁ : ℤ → ℤ → ℤ
ghost₁ x₀ x₁ = x₀ ^ p + + p * x₁

S₁ : ℤ → ℤ → ℤ → ℤ → ℤ
S₁ x₀ x₁ y₀ y₁ = x₁ + y₁ + WC.carry x₀ y₀

P₁ : ℤ → ℤ → ℤ → ℤ → ℤ
P₁ x₀ x₁ y₀ y₁ = x₀ ^ p * y₁ + y₀ ^ p * x₁ + + p * x₁ * y₁

private
  key : ∀ T P a b c A B → P * c ≡ (A + B) - T → T + P * (a + b + c) ≡ (A + P * a) + (B + P * b)
  key T P a b c A B h =
    trans (S.solve 5 (λ T P a b c → T :+ P :* (a :+ b :+ c) := (T :+ P :* c) :+ (P :* a :+ P :* b)) refl T P a b c)
      (trans (cong (λ t → (T + t) + (P * a + P * b)) h)
        (S.solve 6 (λ T A B P a b → (T :+ ((A :+ B) :- T)) :+ (P :* a :+ P :* b) := (A :+ P :* a) :+ (B :+ P :* b))
           refl T A B P a b))

  ^-* : ∀ x y k → (x * y) ^ k ≡ x ^ k * y ^ k
  ^-* x y ℕ.zero = refl
  ^-* x y (suc k) = trans (cong ((x * y) *_) (^-* x y k))
    (S.solve 4 (λ x y u v → (x :* y) :* (u :* v) := (x :* u) :* (y :* v)) refl x y (x ^ k) (y ^ k))

ghost-sum : ∀ x₀ x₁ y₀ y₁ → ghost₁ (x₀ + y₀) (S₁ x₀ x₁ y₀ y₁) ≡ ghost₁ x₀ x₁ + ghost₁ y₀ y₁
ghost-sum x₀ x₁ y₀ y₁ = key ((x₀ + y₀) ^ p) (+ p) x₁ y₁ (WC.carry x₀ y₀) (x₀ ^ p) (y₀ ^ p) (WC.carry-eq x₀ y₀)

ghost-prod : ∀ x₀ x₁ y₀ y₁ → ghost₁ (x₀ * y₀) (P₁ x₀ x₁ y₀ y₁) ≡ ghost₁ x₀ x₁ * ghost₁ y₀ y₁
ghost-prod x₀ x₁ y₀ y₁ = trans (cong (_+ + p * P₁ x₀ x₁ y₀ y₁) (^-* x₀ y₀ p))
  (S.solve 5 (λ P a b u v → u :* v :+ P :* (u :* b :+ v :* a :+ P :* a :* b) := (u :+ P :* a) :* (v :+ P :* b))
    refl (+ p) x₁ y₁ (x₀ ^ p) (y₀ ^ p))
