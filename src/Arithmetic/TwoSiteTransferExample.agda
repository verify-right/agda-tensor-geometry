{-# OPTIONS --safe --without-K #-}
-- Arithmetic.TwoSiteTransfer.Transfer.ratio-from-prices over the semiring ℕ
-- with its usual order: the price Pw = 4 of a power of rank 4, a = 1, b = 3
-- and ρ = 1 give 1 · 3 ≤ 1 · 4.
module Arithmetic.TwoSiteTransferExample where

open import Data.Nat.Base using (ℕ; zero; suc; _*_; _+_; _≤_; z≤n; s≤s)
import Data.Nat.Properties as NP
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong; subst)
open import Algebra.Properties.Semiring.Mult NP.+-*-semiring using (_×_)
open import Arithmetic.TwoSiteTransfer using (module Transfer)

open Transfer NP.+-*-commutativeSemiring _≤_ using (ratio-from-prices)

-- m × 1 is m in ℕ.
×1 : ∀ m → m × 1 ≡ m
×1 zero = refl
×1 (suc m) = cong suc (×1 m)

resp : ∀ {x y z : ℕ} → x ≤ y → y ≡ z → x ≤ z
resp x≤y refl = x≤y

reflect : ∀ {m n : ℕ} → m × 1 ≤ n × 1 → m ≤ n
reflect {m} {n} h = subst (m ≤_) (×1 n) (subst (_≤ n × 1) (×1 m) h)

-- Pw = 4 = 4 × 1, hypothesis (1 · 3) × 1 ≤ 1 × 4.
check : 3 ≤ 1 * 4
check = ratio-from-prices resp reflect 3 1 4 4 refl
  (subst (_≤ 1 × 4) (sym′ (×1 3)) (s≤s (s≤s (s≤s z≤n))))
  where
  sym′ : ∀ {A : Set} {x y : A} → x ≡ y → y ≡ x
  sym′ refl = refl
