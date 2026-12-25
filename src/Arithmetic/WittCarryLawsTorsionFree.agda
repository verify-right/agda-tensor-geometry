{-# OPTIONS --safe --without-K #-}
-- Laws of the universal Witt carry polynomial c = `carryPoly` in a commutative ring T in which p = (p·1) is cancellable:
--   symmetry, c(0,y) = 0, the cocycle law and homogeneity c(ax,ay) = a^p c(x,y).
-- Each law L ≈ L′ follows from p·L ≈ p·L′, and p·c(x,y) ≈ (x+y)^p − (x^p + y^p) by `carry-identity`.
-- No hypothesis relates p to a prime in T beyond `Prime (suc n)`, used by `carry-identity`.
open import Algebra.Bundles using (CommutativeRing)
open import Data.Nat.Base as ℕ using (ℕ; suc)
open import Data.Nat.Primality using (Prime)
module Arithmetic.WittCarryLawsTorsionFree (n : ℕ) (prime : Prime (suc n)) {k ℓ} (T : CommutativeRing k ℓ) where

open CommutativeRing T
open import Data.Integer.Base using (+_)
import Polynomial.IntegerSolver T as S
open S using (_:=_; _:+_; _:*_; _:-_; :-_)
import Algebra.Properties.Semiring.Exp semiring as E
import Algebra.Properties.Semiring.Mult semiring as M
open import Arithmetic.WittCarryPolynomial using (carryPoly; carry-identity)
open import Arithmetic.WittCarryHom using (module Cong)
open Cong T using (pow-cong; carryPoly-cong)

P : ℕ
P = suc n

-- the integer p as a ring element
pT : Carrier
pT = P M.× 1#

c : Carrier → Carrier → Carrier
c x y = carryPoly commutativeSemiring x y n

_^_ : Carrier → ℕ → Carrier
x ^ k = x E.^ k

×-as-* : ∀ k u → k M.× u ≈ (k M.× 1#) * u
×-as-* ℕ.zero u = sym (zeroˡ u)
×-as-* (suc k) u = trans (+-cong (sym (*-identityˡ u)) (×-as-* k u)) (sym (distribʳ u 1# (k M.× 1#)))

pc-eq : ∀ x y → pT * c x y ≈ (x + y) ^ P - (x ^ P + y ^ P)
pc-eq x y = trans (sym (×-as-* P (c x y)))
  (trans (S.solve 2 (λ a m → m := (a :+ m) :- a) refl (x ^ P + y ^ P) (P M.× c x y))
         (+-congʳ (sym (carry-identity commutativeSemiring x y n prime))))

pow-zero : 0# ^ P ≈ 0#
pow-zero = zeroˡ (0# ^ n)

pow-* : ∀ a b k → (a * b) ^ k ≈ a ^ k * b ^ k
pow-* a b ℕ.zero = sym (*-identityˡ 1#)
pow-* a b (suc k) = trans (*-congˡ (pow-* a b k))
  (S.solve 4 (λ a b x y → (a :* b) :* (x :* y) := (a :* x) :* (b :* y)) refl a b (a ^ k) (b ^ k))

module _ (cancel : ∀ {u v} → pT * u ≈ pT * v → u ≈ v) where

  c-sym : ∀ x y → c x y ≈ c y x
  c-sym x y = cancel (trans (pc-eq x y)
    (trans (+-cong (pow-cong P (+-comm x y)) (-‿cong (+-comm (x ^ P) (y ^ P)))) (sym (pc-eq y x))))

  c-zero : ∀ y → c 0# y ≈ 0#
  c-zero y = cancel (trans (pc-eq 0# y) (trans
    (trans (+-cong (pow-cong P (+-identityˡ y)) (-‿cong (+-congʳ pow-zero)))
           (S.solve 1 (λ a → a :+ :- (S.con (+ 0) :+ a) := S.con (+ 0)) refl (y ^ P)))
    (sym (zeroʳ pT))))

  c-cocycle : ∀ x y z → c x y + c (x + y) z ≈ c y z + c x (y + z)
  c-cocycle x y z = cancel (trans (distribˡ pT (c x y) (c (x + y) z))
    (trans (+-cong (pc-eq x y) (pc-eq (x + y) z))
    (trans mid (sym (trans (distribˡ pT (c y z) (c x (y + z))) (+-cong (pc-eq y z) (pc-eq x (y + z))))))))
    where
    w : (x + y + z) ^ P ≈ (x + (y + z)) ^ P
    w = pow-cong P (+-assoc x y z)
    mid : ((x + y) ^ P - (x ^ P + y ^ P)) + ((x + y + z) ^ P - ((x + y) ^ P + z ^ P))
        ≈ ((y + z) ^ P - (y ^ P + z ^ P)) + ((x + (y + z)) ^ P - (x ^ P + (y + z) ^ P))
    mid = trans (+-congˡ (+-congʳ w))
      (S.solve 6 (λ A B C U V W → (U :- (A :+ B)) :+ (W :- (U :+ C)) := (V :- (B :+ C)) :+ (W :- (A :+ V))) refl
        (x ^ P) (y ^ P) (z ^ P) ((x + y) ^ P) ((y + z) ^ P) ((x + (y + z)) ^ P))

  c-hom : ∀ a b d → c (a * b) (a * d) ≈ a ^ P * c b d
  c-hom a b d = cancel (trans (pc-eq (a * b) (a * d))
    (trans (+-cong pw (-‿cong (+-cong (pow-* a b P) (pow-* a d P))))
    (trans (S.solve 4 (λ X B D U → X :* U :+ :- (X :* B :+ X :* D) := X :* (U :- (B :+ D))) refl (a ^ P) (b ^ P) (d ^ P) ((b + d) ^ P))
    (trans (*-congˡ (sym (pc-eq b d)))
      (S.solve 3 (λ X q u → X :* (q :* u) := q :* (X :* u)) refl (a ^ P) pT (c b d))))))
    where
    pw : (a * b + a * d) ^ P ≈ a ^ P * (b + d) ^ P
    pw = trans (pow-cong P (sym (distribˡ a b d))) (pow-* a (b + d) P)
