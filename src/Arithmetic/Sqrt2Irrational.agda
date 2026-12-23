{-# OPTIONS --safe --without-K #-}
-- No rational number squares to 2.
--
-- If n² = 2d² with gcd(n,d) = 1 then 2 divides n (Euclid's lemma), so
-- 4 | n² = 2d², so 2 | d, contradicting coprimality.
-- Reference: Euclid, Elements X.27 (classical); e.g. Hardy and Wright,
-- An Introduction to the Theory of Numbers, Thm 43.
module Arithmetic.Sqrt2Irrational where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _+_; _*_)
open import Data.Nat.Divisibility using (_∣_; divides; quotient)
open import Data.Nat.Primality using (Prime; prime?; euclidsLemma)
open import Data.Nat.Coprimality using (Coprime; recompute)
import Data.Nat.Properties as ℕP
open import Data.Nat.Tactic.RingSolver using (solve-∀)
open import Data.Integer.Base as ℤ using (ℤ; +_)
import Data.Integer.Properties as ℤP
open import Data.Rational.Base as Q using (ℚ; mkℚ; 1ℚ)
import Data.Rational.Properties as QP
import Data.Rational.Unnormalised.Base as ℚᵘ
open ℚᵘ using (*≡*)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Product.Base using (_,_)
open import Data.Empty using (⊥)
open import Relation.Nullary.Decidable.Core using (toWitness)
open import Data.Unit.Base using (tt)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong)

private
  2-prime : Prime 2
  2-prime = toWitness {a? = prime? 2} tt

  even : ∀ a → 2 ∣ a * a → 2 ∣ a
  even a h with euclidsLemma a a 2-prime h
  ... | inj₁ p = p
  ... | inj₂ p = p

-- n² = 2d², gcd(n,d) = 1: impossible.
nat-sqrt2 : ∀ n d → Coprime n d → n ℕ.* n ≡ 2 ℕ.* (d ℕ.* d) → ⊥
nat-sqrt2 n d cop eq with even n (divides (d ℕ.* d) (trans eq (ℕP.*-comm 2 (d ℕ.* d))))
... | divides k refl with even d (divides (k ℕ.* k) (ℕP.*-cancelˡ-≡ (d ℕ.* d) ((k ℕ.* k) ℕ.* 2) 2 (trans (sym eq) (ring k))))
  where ring : ∀ k → (k ℕ.* 2) ℕ.* (k ℕ.* 2) ≡ 2 ℕ.* ((k ℕ.* k) ℕ.* 2)
        ring = solve-∀
... | divides j d≡2j = absurd (cop (divides k refl , divides j d≡2j))
  where absurd : 2 ≡ 1 → ⊥
        absurd ()

-- No rational number squares to 2.
no-sqrt2 : ∀ q → q Q.* q ≡ 1ℚ Q.+ 1ℚ → ⊥
no-sqrt2 q@(mkℚ n d₁ cop) eq with subst (λ r → Q.toℚᵘ r ℚᵘ.≃ Q.toℚᵘ q ℚᵘ.* Q.toℚᵘ q) eq (QP.toℚᵘ-homo-* q q)
  where open import Relation.Binary.PropositionalEquality using (subst)
... | *≡* e = nat-sqrt2 ℤ.∣ n ∣ (suc d₁) (recompute cop)
  (trans (sym (ℤP.abs-* n n))
  (trans (cong ℤ.∣_∣ (sym (ℤP.*-identityʳ (n ℤ.* n))))
  (trans (sym (cong ℤ.∣_∣ e))
         (trans (ℤP.abs-* (+ 2) (+ suc d₁ ℤ.* + suc d₁)) (cong (2 ℕ.*_) (ℤP.abs-* (+ suc d₁) (+ suc d₁)))))))
