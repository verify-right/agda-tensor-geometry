{-# OPTIONS --safe --without-K #-}
-- Absorption identity (k+1)·C(n+1,k+1) = (n+1)·C(n,k) and, for a prime p and 0 < k < p, p ∣ C(p,k).
-- Absorption: Graham–Knuth–Patashnik, Concrete Mathematics, eq. (5.5).
-- The quotient C(p,k)/p gives the integral coefficients of the Witt carry polynomial
--   Σ_{0<k<p} (1/p)·C(p,k)·x^k·y^(p−k).
module Arithmetic.BinomialPrimeDivisibility where

open import Data.Nat.Base using (ℕ; _≤_; _≮_; zero; suc; _+_; _*_; _<_; s≤s; z≤n)
open import Data.Nat.Combinatorics using (_C_; nCk+nC[k+1]≡[n+1]C[k+1]; k>n⇒nCk≡0; nC1≡n)
open import Data.Nat.Divisibility using (_∣_; divides; ∣-refl; ∣-trans; *-pres-∣)
open import Data.Nat.Primality using (Prime; euclidsLemma)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Empty using (⊥-elim)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂)
import Data.Nat.Properties as NP
open import Data.Nat.Solver using (module +-*-Solver)
open +-*-Solver using (solve; _:+_; _:*_; _:=_; con)
open import Data.Nat.Divisibility using (m∣m*n; ∣n⇒∣m*n; ∣⇒≤)

-- Pure arithmetic step of the induction, in abstract variables.
step : ∀ n k a b c d → suc k * a ≡ suc n * c → suc (suc k) * b ≡ suc n * d → c + d ≡ a →
       suc (suc k) * (a + b) ≡ suc (suc n) * a
step n k a b c d h1 h2 h3 =
  trans (solve 6 (λ n k a b c d → (con 2 :+ k) :* (a :+ b) := ((con 1 :+ k) :* a :+ a) :+ (con 2 :+ k) :* b)
                 refl n k a b c d)
  (trans (cong₂ (λ u v → (u + a) + v) h1 h2)
  (trans (solve 5 (λ n a c d a' → ((con 1 :+ n) :* c :+ a) :+ (con 1 :+ n) :* d := (con 1 :+ n) :* (c :+ d) :+ a)
                  refl n a c d a)
  (trans (cong (λ t → suc n * t + a) h3)
         (solve 2 (λ n a → (con 1 :+ n) :* a :+ a := (con 2 :+ n) :* a) refl n a))))

Cz : ∀ n k → n < k → n C k ≡ 0
Cz n k n<k = k>n⇒nCk≡0 n<k

C0 : ∀ {n} → n C 0 ≡ 1
C0 = refl

absorb : ∀ n k → suc k * (suc n C suc k) ≡ suc n * (n C k)
absorb zero zero = refl
absorb zero (suc k) = trans (cong (suc (suc k) *_) (Cz 1 (suc (suc k)) (s≤s (s≤s z≤n)))) (trans (NP.*-zeroʳ (suc (suc k))) (sym (cong (1 *_) (Cz 0 (suc k) (s≤s z≤n)))))
absorb (suc n) zero = trans (NP.*-identityˡ (suc (suc n) C 1)) (trans (nC1≡n (suc (suc n))) (sym (trans (cong (suc (suc n) *_) (C0 {suc n})) (NP.*-identityʳ (suc (suc n))))))
absorb (suc n) (suc k) =
  trans (cong (suc (suc k) *_) (sym (nCk+nC[k+1]≡[n+1]C[k+1] (suc n) (suc k))))
        (trans (step n k (suc n C suc k) (suc n C suc (suc k)) (n C k) (n C suc k)
                  (absorb n k) (absorb n (suc k)) (nCk+nC[k+1]≡[n+1]C[k+1] n k))
               refl)


-- p ∣ C(p,k) for 0 < k < p.
prime-∣-choose : ∀ n j → Prime (suc n) → suc j < suc n → suc n ∣ (suc n C suc j)
prime-∣-choose n j pp j<n = go (euclidsLemma (suc j) (suc n C suc j) pp div)
  where
    div : suc n ∣ suc j * (suc n C suc j)
    div = divides (n C j) (trans (absorb n j) (NP.*-comm (suc n) (n C j)))
    go : suc n ∣ suc j ⊎ suc n ∣ (suc n C suc j) → suc n ∣ (suc n C suc j)
    go (inj₂ q) = q
    go (inj₁ q) = ⊥-elim (NP.<⇒≱ j<n (∣⇒≤ q))
