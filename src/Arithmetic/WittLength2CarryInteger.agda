{-# OPTIONS --safe --without-K #-}
-- The `Carry` interface of `Arithmetic.WittLength2Carry` over ℤ for an arbitrary prime p = n + 1,
-- with φ(x) = x^p and carry = `Arithmetic.WittCarryPolynomialInteger.poly-carry`.
-- Symmetry, c(0,b) = 0 and the cocycle law come from `Arithmetic.WittCarry` (cancelling p in ℤ);
-- homogeneity c(ab,ad) = a^p c(b,d) is likewise proved after cancelling p.
-- Over a ring with p-torsion this cancellation is unavailable: see `Arithmetic.WittLength2CarryInstances`.
open import Data.Nat.Base as ℕ using (ℕ; suc)
open import Data.Nat.Primality using (Prime)
module Arithmetic.WittLength2CarryInteger (n : ℕ) (prime : Prime (suc n)) where

open import Data.Integer.Base using (ℤ; +_; _+_; _-_; _*_; -_; 0ℤ; 1ℤ)
import Data.Integer.Properties as ZP
open import Relation.Binary.PropositionalEquality as P using (_≡_; refl; sym; trans; cong; cong₂)
open import Arithmetic.WittCarry using (_^_; carry-cocycle; carry-symmetric; carry-unit)
open import Arithmetic.WittCarryPolynomialInteger using (poly-carry; poly-carry-eq)
open import Arithmetic.WittLength2Carry ZP.+-*-commutativeRing using (Carry)
import Polynomial.IntegerSolver ZP.+-*-commutativeRing as S
open S using (_:=_; _:+_; _:*_; _:-_)

private
  p = + suc n
  c = poly-carry n
  ceq = poly-carry-eq n prime

  ^-* : ∀ a b k → (a * b) ^ k ≡ a ^ k * b ^ k
  ^-* a b ℕ.zero = refl
  ^-* a b (suc k) = trans (cong ((a * b) *_) (^-* a b k))
    (S.solve 4 (λ a b x y → (a :* b) :* (x :* y) := (a :* x) :* (b :* y)) refl a b (a ^ k) (b ^ k))

  cancel : ∀ {u v} → p * u ≡ p * v → u ≡ v
  cancel {u} {v} = ZP.*-cancelˡ-≡ p u v

  1^ : ∀ k → 1ℤ ^ k ≡ 1ℤ
  1^ ℕ.zero = refl
  1^ (suc k) = trans (ZP.*-identityˡ (1ℤ ^ k)) (1^ k)

  hom : ∀ a b d → c (a * b) (a * d) ≡ a ^ suc n * c b d
  hom a b d = cancel (trans (ceq (a * b) (a * d)) (sym
    (trans (S.solve 3 (λ q X u → q :* (X :* u) := X :* (q :* u)) refl p (a ^ suc n) (c b d))
    (trans (cong (a ^ suc n *_) (ceq b d)) (sym E)))))
    where
    q : (a * b + a * d) ^ suc n ≡ a ^ suc n * (b + d) ^ suc n
    q = trans (cong (_^ suc n) (sym (ZP.*-distribˡ-+ a b d))) (^-* a (b + d) (suc n))
    E : ((a * b) ^ suc n + (a * d) ^ suc n) - (a * b + a * d) ^ suc n
        ≡ a ^ suc n * ((b ^ suc n + d ^ suc n) - (b + d) ^ suc n)
    E = trans (cong₂ (λ u v → (u + v) - (a * b + a * d) ^ suc n) (^-* a b (suc n)) (^-* a d (suc n)))
        (trans (cong (λ t → (a ^ suc n * b ^ suc n + a ^ suc n * d ^ suc n) - t) q)
          (S.solve 4 (λ X B D T → (X :* B :+ X :* D) :- X :* T := X :* ((B :+ D) :- T)) refl (a ^ suc n) (b ^ suc n) (d ^ suc n) ((b + d) ^ suc n)))

  φ+ : ∀ a b → (a + b) ^ suc n + p * c a b ≡ a ^ suc n + b ^ suc n
  φ+ a b = trans (cong (λ t → (a + b) ^ suc n + t) (ceq a b))
    (S.solve 3 (λ S A B → S :+ ((A :+ B) :- S) := A :+ B) refl ((a + b) ^ suc n) (a ^ suc n) (b ^ suc n))

ℤ-Carry : Carry
ℤ-Carry = record
  { p = p
  ; φ = _^ suc n
  ; carry = c
  ; φ-cong = cong (_^ suc n)
  ; carry-cong = cong₂ c
  ; φ-0 = ZP.*-zeroˡ (0ℤ ^ n)
  ; φ-1 = trans (ZP.*-identityˡ (1ℤ ^ n)) (1^ n)
  ; φ-* = λ a b → ^-* a b (suc n)
  ; φ-+ = φ+
  ; c-sym = carry-symmetric n c ceq
  ; c-zero = λ b → trans (carry-symmetric n c ceq 0ℤ b) (carry-unit n c ceq b)
  ; c-cocycle = carry-cocycle n c ceq
  ; c-hom = hom
  }
