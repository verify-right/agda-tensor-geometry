{-# OPTIONS --safe --without-K #-}
-- A nonnegative rational is a quotient of natural numbers.
--
-- For q ≥ 0 in ℚ, `fraction q` returns a numerator a and a denominator
-- b ≠ 0 in ℕ with q · b = a in ℚ (the numerator and denominator of the normal
-- form). The proof compares both sides in ℚᵘ, where the product of
-- fractions is computed on representatives.
module Arithmetic.RationalFraction where

open import Arithmetic.RadicalIndep using (ℕ→ℚ≃)
open import Arithmetic.RadicalTower using (ℕ→ℚ)
open import Data.Integer.Base as ℤ using (ℤ; +_; -[1+_])
import Data.Integer.Tactic.RingSolver as ZS
open import Data.Nat.Base as ℕ using (ℕ; zero; suc)
open import Data.Rational.Base using (ℚ; mkℚ; 0ℚ; toℚᵘ; _≤_; _*_; nonNegative)
import Data.Rational.Properties as Q
open import Data.Rational.Unnormalised.Base as ℚᵘ using (ℚᵘ; mkℚᵘ; *≡*)
import Data.Rational.Unnormalised.Properties as Qᵘ
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl)

record Fraction (q : ℚ) : Set where
  field
    num den : ℕ
    den≢0   : den ≢ 0
    eq      : q * ℕ→ℚ den ≡ ℕ→ℚ num

private
  core : ∀ k d → mkℚᵘ (+ k) d ℚᵘ.* mkℚᵘ (+ suc d) 0 ℚᵘ.≃ mkℚᵘ (+ k) 0
  core k d = *≡* (e (+ k) (+ suc d))
    where e : ∀ x y → (x ℤ.* y) ℤ.* (+ 1) ≡ x ℤ.* (y ℤ.* + 1)
          e = ZS.solve-∀

fraction : ∀ q → 0ℚ ≤ q → Fraction q
fraction (mkℚ (+ k) d c) _ = record
  { num = k ; den = suc d ; den≢0 = λ () ; eq = Q.toℚᵘ-injective chain }
  where
  q = mkℚ (+ k) d c
  chain : toℚᵘ (q * ℕ→ℚ (suc d)) ℚᵘ.≃ toℚᵘ (ℕ→ℚ k)
  chain = Qᵘ.≃-trans {toℚᵘ (q * ℕ→ℚ (suc d))} {toℚᵘ q ℚᵘ.* toℚᵘ (ℕ→ℚ (suc d))} {toℚᵘ (ℕ→ℚ k)}
    (Q.toℚᵘ-homo-* q (ℕ→ℚ (suc d)))
    (Qᵘ.≃-trans {toℚᵘ q ℚᵘ.* toℚᵘ (ℕ→ℚ (suc d))} {mkℚᵘ (+ k) d ℚᵘ.* mkℚᵘ (+ suc d) 0} {toℚᵘ (ℕ→ℚ k)}
      (Qᵘ.*-cong {toℚᵘ q} {mkℚᵘ (+ k) d} {toℚᵘ (ℕ→ℚ (suc d))} {mkℚᵘ (+ suc d) 0} (*≡* refl) (ℕ→ℚ≃ (suc d)))
      (Qᵘ.≃-trans {mkℚᵘ (+ k) d ℚᵘ.* mkℚᵘ (+ suc d) 0} {mkℚᵘ (+ k) 0} {toℚᵘ (ℕ→ℚ k)}
        (core k d) (Qᵘ.≃-sym {toℚᵘ (ℕ→ℚ k)} {mkℚᵘ (+ k) 0} (ℕ→ℚ≃ k))))
fraction (mkℚ -[1+ n ] d c) h with nonNegative h
... | ()
