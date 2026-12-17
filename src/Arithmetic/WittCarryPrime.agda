{-# OPTIONS --safe --without-K #-}
-- For a prime p the Witt carry exists over ℤ: p ∣ x^p + y^p − (x+y)^p, by the Frobenius identity
-- (x + y)^p = x^p + y^p in ℤ/p (`Algebra.Frobenius.Characteristic.frobenius-+` over `Arithmetic.IntegerModRing`).
-- `carry p x y` is the quotient and `carry-eq` the defining equation, so `Arithmetic.WittCarry` applies:
-- `cocycle`, `symmetric`, `unit`.
module Arithmetic.WittCarryPrime where

open import Data.Nat.Base as ℕ using (ℕ; suc)
open import Data.Nat.Primality using (Prime)
open import Data.Integer.Base using (ℤ; +_; _+_; _-_; _*_; -_; 0ℤ; 1ℤ)
import Data.Integer.Properties as ZP
open import Data.Integer.Divisibility.Signed using (_∣_; ∣m⇒∣-m; divides; quotient)
open import Relation.Binary.PropositionalEquality as P using (_≡_; cong; trans; sym)
import Arithmetic.IntegerModRing as IM
import Algebra.Frobenius as F
import Algebra.Properties.Semiring.Mult
import Algebra.Properties.Semiring.Exp
open import Algebra.Bundles using (CommutativeRing)
open import Arithmetic.WittCarry as W using (_^_)
import Polynomial.IntegerSolver ZP.+-*-commutativeRing as S
open S using (_:=_; _:+_; _:-_; :-_)

module _ (n : ℕ) (prime : Prime (suc n)) where
  private
    p = suc n
    module Fr = F (IM.ℤmod (+ p))
    open Algebra.Properties.Semiring.Mult (CommutativeRing.semiring (IM.ℤmod (+ p))) using (_×_)

    ×-one : ∀ k → k × 1ℤ ≡ + k
    ×-one ℕ.zero = P.refl
    ×-one (suc k) = cong (λ t → 1ℤ + t) (×-one k)

    char : IM._≈_ (+ p) (p × 1ℤ) 0ℤ
    char = P.subst (λ t → (+ p) ∣ (t - 0ℤ)) (sym (×-one p)) (divides 1ℤ (trans (ZP.+-identityʳ (+ p)) (sym (ZP.*-identityˡ (+ p)))))

    open Fr.Characteristic prime char using (frobenius-+)
    open Algebra.Properties.Semiring.Exp (CommutativeRing.semiring (IM.ℤmod (+ p))) renaming (_^_ to _^ᴿ_) using ()

    pow-eq : ∀ x k → x ^ᴿ k ≡ x ^ k
    pow-eq x ℕ.zero = P.refl
    pow-eq x (suc k) = cong (x *_) (pow-eq x k)

    frob : ∀ x y → IM._≈_ (+ p) ((x + y) ^ p) (x ^ p + y ^ p)
    frob x y = P.subst₂ (IM._≈_ (+ p)) (pow-eq (x + y) p) (P.cong₂ _+_ (pow-eq x p) (pow-eq y p)) (frobenius-+ x y)

    divides-carry : ∀ x y → (+ p) ∣ ((x ^ p + y ^ p) - (x + y) ^ p)
    divides-carry x y = P.subst ((+ p) ∣_)
      (S.solve 3 (λ s a b → :- (s :- (a :+ b)) := (a :+ b) :- s) P.refl ((x + y) ^ p) (x ^ p) (y ^ p))
      (∣m⇒∣-m (frob x y))

  carry : ℤ → ℤ → ℤ
  carry x y = quotient (divides-carry x y)

  carry-eq : ∀ x y → + p * carry x y ≡ (x ^ p + y ^ p) - (x + y) ^ p
  carry-eq x y = trans (ZP.*-comm (+ p) (carry x y)) (sym (_∣_.equality (divides-carry x y)))

  cocycle : ∀ x y z → carry x y + carry (x + y) z ≡ carry y z + carry x (y + z)
  cocycle = W.carry-cocycle n carry carry-eq

  symmetric : ∀ x y → carry x y ≡ carry y x
  symmetric = W.carry-symmetric n carry carry-eq

  unit : ∀ x → carry x 0ℤ ≡ 0ℤ
  unit = W.carry-unit n carry carry-eq
