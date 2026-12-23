{-# OPTIONS --safe --without-K #-}
-- Budgeted descent: if every step lowers a natural-number measure f and
-- costs at most C, then every run from s costs at most C · f s, and the
-- step relation is well-founded.
module Arithmetic.BudgetedDescent where

open import Data.Nat.Base using (ℕ; zero; suc; _+_; _*_; _≤_; _<_; z≤n; s≤s)
import Data.Nat.Properties as N
open import Data.Nat.Induction using (<-wellFounded)
open import Induction.WellFounded using (Acc; WellFounded; acc)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong)

module Descent {S : Set} (Step : S → S → Set) (cost : ∀ {s t} → Step s t → ℕ)
         (f : S → ℕ) (C : ℕ)
         (decreasing : ∀ {s t} → Step s t → f t < f s)
         (bounded : ∀ {s t} (p : Step s t) → cost p ≤ C) where

  -- Runs with their accumulated cost.
  infixr 5 _▷_
  data Run : S → S → ℕ → Set where
    stop : ∀ {s} → Run s s 0
    _▷_  : ∀ {s t u k} (p : Step s t) → Run t u k → Run s u (cost p + k)

  budget : ∀ {s u k} → Run s u k → k ≤ C * f s
  budget stop = z≤n
  budget {s} (_▷_ {t = t} p r) = N.≤-trans (N.+-mono-≤ (bounded p) (budget r)) (N.≤-trans
    (N.≤-reflexive (sym (N.*-suc C (f t))))
    (N.*-monoʳ-≤ C (decreasing p)))

  -- Steps cannot continue forever.
  wf : WellFounded (λ t s → Step s t)
  wf s = go s (<-wellFounded (f s))
    where
    go : ∀ s → Acc _<_ (f s) → Acc (λ t s → Step s t) s
    go s (acc rs) = acc (λ {t} p → go t (rs (decreasing p)))
