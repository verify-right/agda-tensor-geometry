{-# OPTIONS --safe --without-K #-}
-- The prime exponent vector λ(n) : ℕ → ℕ, λ(n)(p) = v_p(n) for prime p and 0 otherwise; λ(0) = 0.
-- Laws (for n, m ≥ 1): λ(1) = 0, λ(m·n) = λ(m) + λ(n), and for primes p, r: λ(r)(p) = [p = r].
-- Euclid's lemma (Elements VII.30) enters through `Arithmetic.PrimeValuation.valuation-mul`.
module Arithmetic.PrimeExponent where

open import Data.Nat.Base
open import Data.Nat.Properties
open import Data.Nat.Divisibility using (_∣_; ∣1⇒≡1)
open import Data.Nat.Primality using (Prime; prime?; prime⇒irreducible)
open import Data.Sum.Base using (inj₁; inj₂)
open import Data.Empty using (⊥; ⊥-elim)
open import Relation.Nullary using (yes; no; ¬_; Dec)
open import Relation.Binary.PropositionalEquality
import Arithmetic.PrimeValuation as V

vq : ℕ → ℕ → ℕ
vq q zero = 0
vq q (suc n) = V.valuation q (suc n)

ifPrime : ∀ {p} → Dec (Prime p) → ℕ → ℕ
ifPrime (yes _) x = x
ifPrime (no _) x = 0

-- v_p(n) for prime p; 0 at non-primes.
pv : ℕ → ℕ → ℕ
pv zero n = 0
pv (suc zero) n = 0
pv (suc (suc q)) n = ifPrime (prime? (suc (suc q))) (vq q n)

-- the exponent vector of n
λ′ : ℕ → ℕ → ℕ
λ′ n p = pv p n

ifPrime-yes : ∀ {p} (d : Dec (Prime p)) → Prime p → ∀ x → ifPrime d x ≡ x
ifPrime-yes (yes _) _ x = refl
ifPrime-yes (no ¬p) pp x = ⊥-elim (¬p pp)

ifPrime-no : ∀ {p} (d : Dec (Prime p)) → ¬ Prime p → ∀ x → ifPrime d x ≡ 0
ifPrime-no (yes pp) ¬p x = ⊥-elim (¬p pp)
ifPrime-no (no _) _ x = refl

pv-prime : ∀ q → Prime (suc (suc q)) → ∀ n → pv (suc (suc q)) n ≡ vq q n
pv-prime q pp n = ifPrime-yes (prime? (suc (suc q))) pp (vq q n)

pv-nonprime : ∀ q → ¬ Prime (suc (suc q)) → ∀ n → pv (suc (suc q)) n ≡ 0
pv-nonprime q np n = ifPrime-no (prime? (suc (suc q))) np (vq q n)

-- multiplicativity
pv-mul : ∀ p a b → pv p (suc a * suc b) ≡ pv p (suc a) + pv p (suc b)
pv-mul zero a b = refl
pv-mul (suc zero) a b = refl
pv-mul (suc (suc q)) a b with prime? (suc (suc q))
... | yes pp = V.valuation-mul q pp (suc a) (suc b)
... | no np = refl

-- exponent of a given factorisation
pv-unique : ∀ q → Prime (suc (suc q)) → ∀ n (F : V.Factorization q (suc n)) →
  pv (suc (suc q)) (suc n) ≡ V.exponent F
pv-unique q pp n F = trans (pv-prime q pp (suc n)) (V.exponent-unique q (V.factorize q (suc n)) F)

pv-1 : ∀ p → pv p 1 ≡ 0
pv-1 zero = refl
pv-1 (suc zero) = refl
pv-1 (suc (suc q)) with prime? (suc (suc q))
... | yes pp = V.exponent-unique q (V.factorize q 1) (V.factorization 0 1 refl (λ h → case (∣1⇒≡1 h)))
  where case : ∀ {k} → suc (suc k) ≡ 1 → ⊥
        case ()
... | no np = refl

-- v_p(p) = 1
pv-self : ∀ q → Prime (suc (suc q)) → pv (suc (suc q)) (suc (suc q)) ≡ 1
pv-self q pp = pv-unique q pp (suc q) (V.factorization 1 1 (sym (trans (*-identityʳ (suc (suc q) ^ 1)) (^-identityʳ (suc (suc q))))) (λ h → case (∣1⇒≡1 h)))
  where case : ∀ {k} → suc (suc k) ≡ 1 → ⊥
        case ()

-- v_p(r) = 0 for distinct primes p ≠ r
pv-other : ∀ q r → Prime (suc (suc q)) → Prime r → suc (suc q) ≢ r → pv (suc (suc q)) r ≡ 0
pv-other q zero pp () ne
pv-other q (suc r) pp pr ne = pv-unique q pp r (V.factorization 0 (suc r) (sym (+-identityʳ (suc r))) not∣)
  where
  not∣ : ¬ suc (suc q) ∣ suc r
  not∣ h with prime⇒irreducible pr h
  ... | inj₁ ()
  ... | inj₂ e = ne e
