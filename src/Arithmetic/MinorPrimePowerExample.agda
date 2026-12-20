{-# OPTIONS --safe --without-K #-}
module Arithmetic.MinorPrimePowerExample where

open import Data.Nat.Base using (_≤_)
open import Data.Nat.Divisibility using (_∣_)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.List.Base using ([]; _∷_)
open import Data.List.Relation.Unary.All using ([]; _∷_)
open import Data.List.Relation.Unary.Unique.Propositional using ([]; _∷_)
open import Data.Nat.Primality using (prime?)
open import Relation.Nullary.Decidable using (from-yes)
open import Data.Integer.Base using (+_)
open import Data.Integer.Divisibility.Signed using (divides)
import Data.Integer.Properties as Z
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Algebra.Bundles using (CommutativeRing)
open import Matrix.Base (CommutativeRing.semiring Z.+-*-commutativeRing) using (Matrix)
open import Integer.Smith using (smith)
open import Arithmetic.IntegerRational using (ι)
open import Arithmetic.RationalRank using (Rank; smith-rank)
open import Arithmetic.SmithMinor using (module Certificate)
open import Arithmetic.SmithPrimeBudget using (module For)
open import Arithmetic.MinorPrimePower

-- X = diag(4, 9) has rank 2 and Smith index 36.
-- Modulo 4 it is congruent to diag(0, 9); modulo 9 to diag(4, 0).
-- Each approximant has rank 1.
private
  X B₂ B₃ : Matrix 2 2
  X zero zero = + 4
  X (suc zero) (suc zero) = + 9
  X _ _ = + 0
  B₂ (suc zero) (suc zero) = + 9
  B₂ _ _ = + 0
  B₃ zero zero = + 4
  B₃ _ _ = + 0

  rank₂ : Rank (λ i j → ι (B₂ i j)) 1
  rank₂ = smith-rank (smith B₂)

  rank₃ : Rank (λ i j → ι (B₃ i j)) 1
  rank₃ = smith-rank (smith B₃)

  approximant₂ : Approximant (smith X) 0 2 1
  approximant₂ = approximant B₂ rank₂ λ where
    zero zero → divides (+ 1) refl
    zero (suc zero) → divides (+ 0) refl
    (suc zero) zero → divides (+ 0) refl
    (suc zero) (suc zero) → divides (+ 0) refl

  approximant₃ : Approximant (smith X) 1 2 1
  approximant₃ = approximant B₃ rank₃ λ where
    zero zero → divides (+ 0) refl
    zero (suc zero) → divides (+ 0) refl
    (suc zero) zero → divides (+ 0) refl
    (suc zero) (suc zero) → divides (+ 1) refl

index : Certificate.d (smith X) ≡ 36
index = refl

-- 2^(2·(2 ∸ 1)) ∣ 36, so v₂(36) ≥ 2.
two-adic : 2 ≤ For.weight (smith X) 0
two-adic = valuation-bound (smith X) 0 B₂ 2 rank₂ (Approximant.close approximant₂)

-- The two local certificates multiply: 4 · 9 ∣ 36.
both-primes : 36 ∣ 36
both-primes = approximant-budget (smith X) {qs = 0 ∷ 1 ∷ []} (λ _ → 2) (λ _ → 1)
  (from-yes (prime? 2) ∷ from-yes (prime? 3) ∷ [])
  (((λ ()) ∷ []) ∷ [] ∷ [])
  (approximant₂ ∷ approximant₃ ∷ [])

open import Arithmetic.SmithComparison using (comparison)

-- Both rank losses enter the same Frobenius bound. Keep the arithmetic
-- factored so the type checker need not expand the inequality proof.
open import Data.Nat.Base using (_*_; _^_)

normalized : 2 ^ 2 * (36 * 36) ≤ 97 ^ 2
normalized = comparison (smith X) {qs = 0 ∷ 1 ∷ []} (λ _ → 2) (λ _ → 1)
  (from-yes (prime? 2) ∷ from-yes (prime? 3) ∷ [])
  (((λ ()) ∷ []) ∷ [] ∷ [])
  (approximant₂ ∷ approximant₃ ∷ [])
