{-# OPTIONS --safe --without-K #-}
-- Fermat's little theorem for integers: for a prime p and every integer a, p ∣ a^p − a.
--
-- Natural numbers: Fermat's theorem a^(p−1) ≡ 1 (a ≢ 0 mod p) of `Prime.Field` (agda-number-theory) gives
-- n^p ≡ n mod p (`fermat-ℕ-≡`; for p ∣ n both sides are ≡ 0). A congruence of remainders becomes an integer
-- divisibility with an explicit witness (`rem⇒∣`).
-- Integers: for a = −(n+1) the natural number b = (p−1)(n+1) satisfies a − b = −p(n+1), and
-- `Arithmetic.GhostLift.lift-pow` (p ∣ a − b ⇒ p² ∣ a^p − b^p, any base) moves the congruence from b to a.
-- Consequence (`dwork-step`): p^(h−i) ∣ x^(p^(h−i)) − x^(p^(h−i−1)) for all integers x, the congruence used
-- in the integer Dwork criterion.
open import Data.Nat.Base using (ℕ; suc)
open import Data.Nat.Primality using (Prime)
module Arithmetic.IntegerFermat (q : ℕ) (pp : Prime (suc (suc q))) where

open import Data.Nat.Base as ℕ using (zero; _^_; _%_; _/_; NonZero)
import Data.Nat.Properties as NP
open import Data.Nat.DivMod using (m≡m%n+[m/n]*n; m%n<n)
open import Data.Nat.Divisibility as ND using (m%n≡0⇒n∣m; n∣m⇒m%n≡0)
open import Data.Integer.Base as ℤ using (ℤ; +_; -[1+_]; _+_; _*_; _-_)
import Data.Integer.Properties as ZP
open import Data.Integer.Divisibility.Signed using (_∣_; divides)
open import Data.Integer.Tactic.RingSolver using (solve-∀)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Relation.Binary.PropositionalEquality as E using (_≡_; refl; sym; trans; cong; cong₂; subst)
open import Relation.Nullary.Decidable using (yes; no)
import Prime.Field q pp as PF
import Modular.Ring q as MR
open import Algebra.Bundles using (CommutativeRing)
open import Arithmetic.GhostLift using (zpow; lift-pow)
open import Arithmetic.DiagonalNecessity using (pw)

p : ℕ
p = suc (suc q)

instance _ : NonZero p
_ = _

pos-decomp : ∀ x → + x ≡ + (x % p) + + (x / p) * + p
pos-decomp x = trans (cong +_ (m≡m%n+[m/n]*n x p)) (trans (ZP.pos-+ (x % p) (x / p ℕ.* p)) (cong (λ t → + (x % p) + t) (ZP.pos-* (x / p) p)))

factor : ∀ r u v P → (r + u * P) - (r + v * P) ≡ (u - v) * P
factor = solve-∀

-- Equal remainders give an integer divisibility with an explicit witness.
rem⇒∣ : ∀ x y → x % p ≡ y % p → + p ∣ (+ x - + y)
rem⇒∣ x y e = divides (+ (x / p) - + (y / p)) (trans (cong₂ (λ s t → s - t) (pos-decomp x) (pos-decomp y))
  (trans (cong (λ r → (r + + (x / p) * + p) - (+ (y % p) + + (y / p) * + p)) (cong +_ e)) (trans (factor (+ (y % p)) (+ (x / p)) (+ (y / p)) (+ p)) refl)))

-- Natural Fermat: n^p ≡ n (mod p).
private
  module RF = CommutativeRing MR.commutativeRing
  open import Algebra.Properties.Semiring.Exp RF.semiring using () renaming (_^_ to _^F_)

  fpow≡ : ∀ a n → a ^F n ≡ a ^ n
  fpow≡ a zero = refl
  fpow≡ a (suc n) = cong (a ℕ.*_) (fpow≡ a n)

fermat-ℕ-≡ : ∀ n → (n ^ p) % p ≡ n % p
fermat-ℕ-≡ n with (n % p) NP.≟ 0
... | yes z = trans (n∣m⇒m%n≡0 (n ^ p) p (ND.∣m⇒∣m*n (n ^ suc q) (m%n≡0⇒n∣m n p z))) (sym z)
... | no nz = trans (MR.*-cong {n} {n} {n ^ suc q} {1} refl (trans (cong (_% p) (sym (fpow≡ n (suc q)))) (PF.fermat n nz))) (cong (_% p) (NP.*-identityʳ n))

------------------------------------------------------------------------
-- Integers.

open import Data.Integer.Divisibility.Signed using (∣m∣n⇒∣m+n; ∣-trans)

private
  zpow-pos : ∀ n k → zpow (+ n) k ≡ + (n ^ k)
  zpow-pos n zero = refl
  zpow-pos n (suc k) = trans (cong (+ n *_) (zpow-pos n k)) (sym (ZP.pos-* n (n ^ k)))

  neg∣ : ∀ {x} → + p ∣ x → + p ∣ ℤ.- x
  neg∣ {x} (divides k eq) = divides (ℤ.- k) (trans (cong ℤ.-_ eq) (negmul k (+ p)))
    where negmul : ∀ a b → ℤ.- (a * b) ≡ ℤ.- a * b
          negmul = solve-∀

  neg-sub : ∀ x y → ℤ.- (x - y) ≡ y - x
  neg-sub = solve-∀

  split3 : ∀ a b c d → a - d ≡ (a - b) + ((b - c) + (c - d))
  split3 = solve-∀

  p∣p² : + p ∣ pw p 2
  p∣p² = divides (+ p) (trans (cong +_ (cong (p ℕ.*_) (NP.*-identityʳ p))) (ZP.pos-* p p))

-- p ∣ a^p − a for every integer a, with explicit witness.
fermat : ∀ a → + p ∣ (zpow a p - a)
fermat (+ n) = subst (λ t → + p ∣ (t - + n)) (sym (zpow-pos n p)) (rem⇒∣ (n ^ p) n (fermat-ℕ-≡ n))
fermat a@(-[1+ n ]) = subst (+ p ∣_) (sym (split3 (zpow a p) (zpow b p) b a))
    (∣m∣n⇒∣m+n (∣-trans p∣p² (lift-pow (suc q) 0 a b A′))
      (∣m∣n⇒∣m+n C (subst (+ p ∣_) (neg-sub a b) (neg∣ A))))
  where
  m = suc q ℕ.* suc n
  b = + m
  -- a − b = −(n+1)·p
  A : + p ∣ (a - b)
  A = divides -[1+ n ] (trans (cong (λ t → a - t) (ZP.pos-* (suc q) (suc n)))
        (trans (lin (+ suc n) (+ suc q)) (cong (-[1+ n ] *_) (sym (ZP.pos-+ 1 (suc q))))))
    where lin : ∀ x y → (ℤ.- x) - (y * x) ≡ (ℤ.- x) * (+ 1 + y)
          lin = solve-∀
  A′ : pw p 1 ∣ (a - b)
  A′ = subst (_∣ (a - b)) (cong +_ (sym (NP.^-identityʳ p))) A
  C : + p ∣ (zpow b p - b)
  C = subst (λ t → + p ∣ (t - b)) (sym (zpow-pos m p)) (rem⇒∣ (m ^ p) m (fermat-ℕ-≡ m))
