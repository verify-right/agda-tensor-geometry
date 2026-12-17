{-# OPTIONS --safe --without-K #-}
-- The first Witt-vector addition carry is a symmetric 2-cocycle.
--
-- For p ≥ 1 let c : ℤ → ℤ → ℤ satisfy p·c(x,y) = x^p + y^p − (x+y)^p (for p prime such a c exists:
-- the binomial coefficients C(p,i), 0 < i < p, are divisible by p; cf. `Arithmetic.GhostLift.binomial-remainder`).
-- c is the carry of the second Witt coordinate: (x,0) + (y,0) = (x+y, c(x,y)) in W₂.
-- Since p·c = δf for the 1-cochain f(x) = x^p, c satisfies, after cancelling p (ℤ has no zero divisors):
--   `carry-cocycle`: c(x,y) + c(x+y,z) = c(y,z) + c(x,y+z)   (associativity of Witt addition in W₂),
--   `carry-symmetric`: c(x,y) = c(y,x)                         (commutativity),
--   `carry-unit`: c(x,0) = 0.
-- Reference: J.-P. Serre, *Local Fields*, Chapter II, §6 (Witt vectors); exact page citation still to be added.
module Arithmetic.WittCarry where

open import Data.Nat.Base as ℕ using (ℕ; suc)
open import Data.Integer.Base using (ℤ; +_; _+_; _-_; _*_; -_; 0ℤ)
import Data.Integer.Properties as ZP
open import Data.Product.Base using (_,_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂)
import Polynomial.IntegerSolver ZP.+-*-commutativeRing as S
open S using (_:=_; _:+_; _:-_; _:*_)

infixr 8 _^_
_^_ : ℤ → ℕ → ℤ
x ^ ℕ.zero = + 1
x ^ suc n = x * x ^ n

module _ (n : ℕ) (c : ℤ → ℤ → ℤ) (carry : ∀ x y → + suc n * c x y ≡ (x ^ suc n + y ^ suc n) - (x + y) ^ suc n) where
  private
    p = + suc n
    cancel : ∀ {a b} → p * a ≡ p * b → a ≡ b
    cancel = ZP.*-cancelˡ-≡ (+ suc n) _ _

  carry-cocycle : ∀ x y z → c x y + c (x + y) z ≡ c y z + c x (y + z)
  carry-cocycle x y z = cancel (trans lhs (trans mid (sym rhs)))
    where
    P = suc n
    lhs : p * (c x y + c (x + y) z) ≡ ((x ^ P + y ^ P) - (x + y) ^ P) + (((x + y) ^ P + z ^ P) - (x + y + z) ^ P)
    lhs = trans (ZP.*-distribˡ-+ p (c x y) (c (x + y) z)) (cong₂ _+_ (carry x y) (carry (x + y) z))
    rhs : p * (c y z + c x (y + z)) ≡ ((y ^ P + z ^ P) - (y + z) ^ P) + ((x ^ P + (y + z) ^ P) - (x + (y + z)) ^ P)
    rhs = trans (ZP.*-distribˡ-+ p (c y z) (c x (y + z))) (cong₂ _+_ (carry y z) (carry x (y + z)))
    mid : ((x ^ P + y ^ P) - (x + y) ^ P) + (((x + y) ^ P + z ^ P) - (x + y + z) ^ P)
        ≡ ((y ^ P + z ^ P) - (y + z) ^ P) + ((x ^ P + (y + z) ^ P) - (x + (y + z)) ^ P)
    mid = trans (S.solve 6 (λ X Y Z A U T → ((X :+ Y) :- A) :+ ((A :+ Z) :- T) := ((Y :+ Z) :- U) :+ ((X :+ U) :- T)) refl
                  (x ^ P) (y ^ P) (z ^ P) ((x + y) ^ P) ((y + z) ^ P) ((x + y + z) ^ P))
                (cong (λ t → ((y ^ P + z ^ P) - (y + z) ^ P) + ((x ^ P + (y + z) ^ P) - t ^ P)) (ZP.+-assoc x y z))

  carry-symmetric : ∀ x y → c x y ≡ c y x
  carry-symmetric x y = cancel (trans (carry x y) (trans
    (cong₂ (λ a b → a - b ^ suc n) (ZP.+-comm (x ^ suc n) (y ^ suc n)) (ZP.+-comm x y)) (sym (carry y x))))

  carry-unit : ∀ x → c x 0ℤ ≡ 0ℤ
  carry-unit x = cancel (trans (carry x 0ℤ) (trans
    (cong (λ t → (x ^ suc n + t) - (x + 0ℤ) ^ suc n) (ZP.*-zeroˡ (0ℤ ^ n)))
    (trans (cong (λ t → (x ^ suc n + 0ℤ) - t ^ suc n) (ZP.+-identityʳ x))
    (trans (cong (_- x ^ suc n) (ZP.+-identityʳ (x ^ suc n))) (trans (ZP.+-inverseʳ (x ^ suc n)) (sym (ZP.*-zeroʳ p)))))))
