{-# OPTIONS --safe --without-K #-}
-- Over ℤ the carry polynomial of `Arithmetic.WittCarryPolynomial` satisfies
--   p · (−c_p(x,y)) = x^p + y^p − (x+y)^p,
-- the defining equation of `Arithmetic.WittCarryPrime.carry` (`poly-carry-eq`), so `WittCarry.carry-cocycle`
-- applies to `poly-carry` as well.
module Arithmetic.WittCarryPolynomialInteger where

open import Data.Nat.Base as ℕ using (ℕ; suc)
open import Data.Nat.Primality using (Prime)
open import Data.Integer.Base using (ℤ; +_; _+_; _-_; _*_; -_)
import Data.Integer.Properties as ZP
open import Relation.Binary.PropositionalEquality as P using (_≡_)
open import Arithmetic.WittCarryPolynomial using (carryPoly; carry-identity)
import Arithmetic.WittCarryPrime as WP
open import Arithmetic.WittCarry using (_^_)
import Algebra.Properties.Semiring.Exp as Exp
import Algebra.Properties.Semiring.Mult as Mult
import Algebra.Bundles
import Polynomial.IntegerSolver ZP.+-*-commutativeRing as S
open S using (_:=_; _:+_; _:-_; :-_; _:*_)
import Algebra.Bundles as AB

private
  CS = ZP.+-*-commutativeSemiring
  SRing = AB.CommutativeSemiring.semiring CS
  module E = Exp SRing
  module M = Mult SRing

  pow-eq : ∀ x k → x E.^ k ≡ x ^ k
  pow-eq x ℕ.zero = P.refl
  pow-eq x (suc k) = P.cong (x *_) (pow-eq x k)

  ×-eq : ∀ k u → k M.× u ≡ + k * u
  ×-eq ℕ.zero u = P.refl
  ×-eq (suc k) u = P.trans (P.cong (λ t → u + t) (×-eq k u)) (S.solve 2 (λ k u → u :+ k :* u := (S.con (+ 1) :+ k) :* u) P.refl (+ k) u)

  algebra : ∀ p m a z → z ≡ a + p * m → p * (- m) ≡ a - z
  algebra p m a z P.refl = S.solve 3 (λ p m a → p :* (:- m) := a :- (a :+ p :* m)) P.refl p m a

-- p · (−c_p) = x^p + y^p − (x+y)^p over ℤ.
poly-carry : ℕ → ℤ → ℤ → ℤ
poly-carry n x y = - carryPoly CS x y n

poly-carry-eq : ∀ n (pr : Prime (suc n)) x y → + suc n * poly-carry n x y ≡ (x ^ suc n + y ^ suc n) - (x + y) ^ suc n
poly-carry-eq n pr x y = P.subst₂ (λ a z → + suc n * poly-carry n x y ≡ a - z)
  (P.cong₂ _+_ (pow-eq x (suc n)) (pow-eq y (suc n))) (pow-eq (x + y) (suc n)) eqE
  where
    A : ℤ
    A = x E.^ suc n + y E.^ suc n
    eqE : + suc n * poly-carry n x y ≡ A - (x + y) E.^ suc n
    eqE = algebra (+ suc n) (carryPoly CS x y n) A ((x + y) E.^ suc n)
            (P.trans (carry-identity CS x y n pr) (P.cong (λ t → A + t) (×-eq (suc n) (carryPoly CS x y n))))
