{-# OPTIONS --safe --without-K #-}
-- Big Witt ghost components over ℤ:  g_n(a) = Σ_{d ∣ n} d · a_d^(n/d).
--
-- The coordinates a_d (d ≥ 1) are those of an integer big Witt vector; `ghost a n` sums over d ≤ n with d ∣ n
-- (the term for d = 0 vanishes because of the factor d).
--   `ghost-injective`  g_n(a) = g_n(b) for all n ≥ 1 implies a_n = b_n for all n ≥ 1.
-- Proof: strong induction. g_n(a) = n·a_n + Σ_{d<n, d∣n} d·a_d^(n/d) (`ghost-top`), the second summand depends only
-- on a_d for d < n, and n cancels in ℤ (torsion-free); this fails in torsion rings.
-- Reference: M. Hazewinkel, Witt vectors. Part 1, arXiv:0804.3888, §9 (big Witt vectors, ghost components).
module Arithmetic.BigDwork where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc; NonZero; _<_; _≤_)
import Data.Nat.Properties as NP
open import Data.Nat.Divisibility using (_∣_; _∣?_; divides; quotient; ∣-refl)
open import Data.Nat.Induction using (<-rec)
open import Data.Integer.Base as ℤ using (ℤ; +_; _*_; _+_)
import Data.Integer.Properties as ZP
open import Data.Integer.Tactic.RingSolver using (solve-∀)
open import Data.Empty using (⊥-elim)
open import Relation.Nullary using (¬_)
open import Relation.Nullary.Decidable using (yes; no)
open import Relation.Binary.PropositionalEquality as E using (_≡_; refl; sym; trans; cong; cong₂)
open import Arithmetic.GhostLift using (zpow)
open import Finite.SumZ using (sumZ; sumZ-cong)

-- The term d·a_d^(n/d) when d ∣ n.
term : (ℕ → ℤ) → ℕ → ℕ → ℤ
term a n d with d ∣? n
... | yes dv = + d * zpow (a d) (quotient dv)
... | no _ = + 0

ghost : (ℕ → ℤ) → ℕ → ℤ
ghost a n = sumZ (suc n) (term a n)

-- The terms for d < n depend only on a_d; the term d = 0 vanishes.
-- Unfolding of `term`.
term-no : ∀ a n d → ¬ d ∣ n → term a n d ≡ + 0
term-no a n d nd with d ∣? n
... | yes dv = ⊥-elim (nd dv)
... | no _ = refl

term-zero : ∀ a n → term a n 0 ≡ + 0
term-zero a n with 0 ∣? n
... | yes _ = refl
... | no _ = refl

-- For d ≠ 0 the quotient is determined by d and n.
term-yes : ∀ a n d .{{_ : NonZero d}} (dv : d ∣ n) → term a n d ≡ + d * zpow (a d) (quotient dv)
term-yes a n d dv with d ∣? n
... | yes dv′ = cong (λ k → + d * zpow (a d) k) (NP.*-cancelʳ-≡ (quotient dv′) (quotient dv) d (trans (sym (equation dv′)) (equation dv)))
  where equation : ∀ {x y} (w : x ∣ y) → y ≡ quotient w ℕ.* x
        equation (divides _ eq) = eq
... | no ¬dv = ⊥-elim (¬dv dv)

-- The term of index d depends only on a_d, and vanishes for d = 0.
term-ext : ∀ a b n d → (1 ≤ d → a d ≡ b d) → term a n d ≡ term b n d
term-ext a b n zero h with zero ∣? n
... | yes _ = refl
... | no _ = refl
term-ext a b n d@(suc _) h with d ∣? n
... | yes dv = cong (λ t → + d * zpow t (quotient dv)) (h (NP.0<1+n))
... | no _ = refl

private
  cancelˡ : ∀ a x y → a + x ≡ a + y → x ≡ y
  cancelˡ a x y e = trans (r a x) (trans (cong (λ t → ℤ.- a + t) e) (sym (r a y)))
    where r : ∀ a x → x ≡ ℤ.- a + (a + x)
          r = solve-∀

  quotient-self : ∀ n .{{_ : NonZero n}} (dv : n ∣ n) → quotient dv ≡ 1
  quotient-self n (divides k eq) = NP.*-cancelʳ-≡ k 1 n (trans (sym eq) (sym (NP.*-identityˡ n)))

-- The top term is n · a_n.
top-term : ∀ a n .{{_ : NonZero n}} → term a n n ≡ + n * a n
top-term a n with n ∣? n
... | yes dv = trans (cong (λ k → + n * zpow (a n) k) (quotient-self n dv)) (cong (λ t → + n * t) (ZP.*-identityʳ (a n)))
... | no ¬dv = ⊥-elim (¬dv ∣-refl)

ghost-top : ∀ a n .{{_ : NonZero n}} → ghost a n ≡ sumZ n (term a n) + + n * a n
ghost-top a n = cong (λ t → sumZ n (term a n) + t) (top-term a n)

ghost-injective : ∀ a b → (∀ n → 1 ≤ n → ghost a n ≡ ghost b n) → ∀ n → 1 ≤ n → a n ≡ b n
ghost-injective a b h = <-rec (λ n → 1 ≤ n → a n ≡ b n) (λ n ih → step n (λ m → ih {m}))
  where
  step : ∀ n → (∀ m → m < n → 1 ≤ m → a m ≡ b m) → 1 ≤ n → a n ≡ b n
  step zero ih ()
  step n@(suc n′) ih _ = ZP.*-cancelˡ-≡ (+ n) (a n) (b n) (cancelˡ (sumZ n (term a n)) _ _ eq)
    where
    rest : sumZ n (term a n) ≡ sumZ n (term b n)
    rest = sumZ-cong n (λ d d<n → term-ext a b n d (ih d d<n))
    eq : sumZ n (term a n) + + n * a n ≡ sumZ n (term a n) + + n * b n
    eq = trans (sym (ghost-top a n)) (trans (h n (NP.0<1+n))
           (trans (ghost-top b n) (cong (λ t → t + + n * b n) (sym rest))))
