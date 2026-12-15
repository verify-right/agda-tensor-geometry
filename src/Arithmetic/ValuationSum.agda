{-# OPTIONS --safe --without-K #-}
-- Unique minimum: if v(a) = e and v(b) > e then v(a + b) = e. Precisely, from factorizations a = pᵉu and b = p^{e+d+1}w
-- with p ∤ u, a + b = pᵉ(u + p^{d+1}w) and p ∤ u + p^{d+1}w, because p divides the second summand. No primality of p is needed.
-- Iterating `plus-higher` over a list of higher-valuation terms (not written here) gives the unique-minimum rule for finite sums.
open import Data.Nat.Base using (ℕ)
module Arithmetic.ValuationSum (q : ℕ) where

open import Data.Nat.Base using (ℕ; zero; suc; _+_; _*_; _^_)
import Data.Nat.Properties as NP
open import Data.Nat.Divisibility using (_∣_; ∣m+n∣n⇒∣m; m∣m*n; ∣-trans; n∣m*n)
open import Data.Nat.Tactic.RingSolver using (solve-∀)
open import Relation.Nullary using (¬_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂)
open import NumberTheory.Valuation q using (Factorization; factorization; exponent; unit; equation; coprime; p)

-- p ∣ p^{d+1}·w.
private
  p∣high : ∀ d w → p ∣ p ^ suc d * w
  p∣high d w = ∣-trans (m∣m*n {p} (p ^ d)) (m∣m*n {p * p ^ d} w)

plus-higher : ∀ {a b} (d : ℕ) (u w e : ℕ) → a ≡ p ^ e * u → b ≡ p ^ (e + suc d) * w → ¬ p ∣ u → Factorization (a + b)
plus-higher {a} {b} d u w e ea eb p∤u = factorization e (u + p ^ suc d * w) eq nd
  where
  eq : a + b ≡ p ^ e * (u + p ^ suc d * w)
  eq = trans (cong₂ _+_ ea eb) (trans (cong (p ^ e * u +_) (cong (_* w) (NP.^-distribˡ-+-* p e (suc d))))
    (sym (trans (NP.*-distribˡ-+ (p ^ e) u (p ^ suc d * w)) (cong (p ^ e * u +_) (sym (NP.*-assoc (p ^ e) (p ^ suc d) w))))))
  nd : ¬ p ∣ u + p ^ suc d * w
  nd h = p∤u (∣m+n∣n⇒∣m h (p∣high d w))
