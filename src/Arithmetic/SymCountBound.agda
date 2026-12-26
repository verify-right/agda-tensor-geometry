{-# OPTIONS --safe --without-K #-}
-- Polynomial bound for the symmetric-power term count.
--
-- Problem.  A decomposition of an element of Sym^n(V), dim V = m + 1, into powers of
-- linear forms has at most C(n + m, m) terms, the number of monomials of degree n in
-- m + 1 variables.  `Arithmetic.SlotCount.slots≡choose` identifies that count with the
-- Pascal coefficient `choose (t + m) m`.  Overhead elimination
-- (`Arithmetic.OverheadElim`) needs a bound of the form (n + 1)^D.
--
-- Result.  C(t + m, m) ≤ (t + 1)^m, so the count is polynomial in t of degree m.
-- Proof: Pascal's rule C(t+1+m, m+1) = C(t+1+m, m) + C(t+m+1, m+1) and the induction
-- hypotheses C(t+1+m, m) ≤ (t+2)^m and C(t+m+1, m+1) ≤ (t+1)^(m+1) ≤ (t+1)(t+2)^m,
-- since (t+2)^(m+1) = (t+1)(t+2)^m + (t+2)^m.
module Arithmetic.SymCountBound where

open import Data.Nat.Base using (ℕ; zero; suc; _+_; _*_; _≤_; _^_; z≤n; s≤s)
open import Data.Nat.Properties
open import Probability.FixedWeight using (choose; choose-above)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂)

private
  choose-diag : ∀ n → choose n n ≡ 1
  choose-diag zero = refl
  choose-diag (suc n) =
    trans (cong (choose n n +_) (choose-above n (suc n) (n<1+n n)))
      (trans (+-identityʳ (choose n n)) (choose-diag n))

  -- (t+1)^(m+1) ≤ (t+1)·(t+2)^m
  step : ∀ t m → suc t ^ suc m ≤ suc t * suc (suc t) ^ m
  step t m = *-monoʳ-≤ (suc t) (^-monoˡ-≤ m (n≤1+n (suc t)))

  -- (t+2)^(m+1) = (t+2)^m + (t+1)(t+2)^m
  split : ∀ t m → suc (suc t) ^ suc m ≡ suc (suc t) ^ m + suc t * suc (suc t) ^ m
  split t m = refl

choose-poly : ∀ m t → choose (t + m) m ≤ suc t ^ m
choose-poly zero t = s≤s z≤n
choose-poly (suc m) zero = ≤-reflexive (trans (choose-diag (suc m)) (sym (^-zeroˡ (suc m))))
choose-poly (suc m) (suc t) =
  ≤-trans (+-mono-≤ left right)
    (≤-trans (+-monoʳ-≤ (suc (suc t) ^ m) (step t m)) (≤-reflexive (sym (split t m))))
  where
  left : choose (t + suc m) m ≤ suc (suc t) ^ m
  left = ≤-trans (≤-reflexive (cong (λ n → choose n m) (+-suc t m))) (choose-poly m (suc t))
  right : choose (t + suc m) (suc m) ≤ suc t ^ suc m
  right = choose-poly (suc m) t

-- Client form for certificate families (`Tensor.RateTransfer.Certificates.count`):
-- a term count bounded by the slot count d = C(n + m, m) is bounded by (n + 1)^m.
count-poly : ∀ m n {c} → c ≤ choose (n + m) m → c ≤ suc n ^ m
count-poly m n le = ≤-trans le (choose-poly m n)
