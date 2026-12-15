{-# OPTIONS --safe --without-K #-}
-- The Hasse observations of `Arithmetic.WeightedPolynomial` are the Taylor coefficients of the polynomial at x,
-- so a kernel vector gives divisibility by (X − x)^m.
--
-- `Polynomial.ListTaylor.Propositional` (agda-math) defines taylor x f = f(X + x) by Horner composition and proves
--   (X − x)^m ∣ f  ⇔  the first m Taylor coefficients of f vanish        (`jet⇒divides`, `divides⇒jet`).
-- Here `coeff-taylor` computes the r-th coefficient of f(X + x) for f = c₀ + c₁X + …:
--     coeff r (taylor x f) = Σ_j C(j,r) x^(j−r) c_j,
-- by induction on f with Pascal's rule C(j+1,r+1) = C(j,r) + C(j,r+1) (`shift-successor`).
-- Dependency: `Polynomial.ListTaylor.Propositional` is in the agda-math branch `irreducible-factor` (35766f1), not yet in
-- the revision pinned for the first release.
module Arithmetic.WeightedPolynomialTaylor where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _∸_; _<_; _≤_)
import Data.Nat.Properties as NP
import Data.Fin.Properties
import Data.Fin.Base
open import Data.Fin.Base using (Fin; toℕ) renaming (zero to fz; suc to fs)
open import Data.List.Base using (List; []; _∷_; tabulate)
open import Data.Integer.Base as ℤ using (ℤ; +_)
import Data.Integer.Properties as ZP
open import Data.Integer.Tactic.RingSolver using (solve-∀)
open import Data.Product.Base using (∃; _×_; _,_; Σ)
open import Relation.Nullary using (yes; no)
open import Relation.Binary.PropositionalEquality as E using (_≡_; refl; sym; trans; cong; cong₂)
open import Algebra.Bundles using (CommutativeRing)
open import Matrix.Base (CommutativeRing.semiring ZP.+-*-commutativeRing) using (Matrix; sum; sum-cong-≋)
open import Arithmetic.GhostLift using (zpow)
open import Arithmetic.WeightedPolynomial using (choose; choose-zero; hasse-matrix)
import Polynomial.ListRing.Propositional ZP.+-*-isCommutativeRing as B
import Polynomial.ListTaylor.Propositional ZP.+-*-isCommutativeRing as T

-- Σ_{j ≥ j₀} C(j,r) x^(j−r) c_j over the list of coefficients starting at index j₀.
hsum : ℕ → ℕ → ℤ → List ℤ → ℤ
hsum r j x [] = + 0
hsum r j x (c ∷ f) = (+ choose j r) ℤ.* zpow x (j ∸ r) ℤ.* c ℤ.+ hsum r (suc j) x f

private
  s1-term : ∀ x j c → (+ choose (suc j) 0) ℤ.* zpow x (suc j ∸ 0) ℤ.* c ≡ x ℤ.* ((+ choose j 0) ℤ.* zpow x (j ∸ 0) ℤ.* c)
  s1-term x j c = helper x (zpow x j) c
    where helper : ∀ x P c → (+ 1) ℤ.* (x ℤ.* P) ℤ.* c ≡ x ℤ.* ((+ 1) ℤ.* P ℤ.* c)
          helper = solve-∀

-- Shifting the start index by one multiplies the sum by x (order 0).
shift-zero : ∀ j x f → hsum 0 (suc j) x f ≡ x ℤ.* hsum 0 j x f
shift-zero j x [] = sym (ZP.*-zeroʳ x)
shift-zero j x (c ∷ f) = trans (cong₂ ℤ._+_ (s1-term x j c) (shift-zero (suc j) x f))
  (sym (ZP.*-distribˡ-+ x _ _))

private
  pow-step : ∀ x j r → (+ choose j (suc r)) ℤ.* zpow x (j ∸ r) ≡ x ℤ.* ((+ choose j (suc r)) ℤ.* zpow x (j ∸ suc r))
  pow-step x j r with j NP.<? suc r
  ... | yes lt rewrite choose-zero j (suc r) lt = trans (ZP.*-zeroˡ (zpow x (j ∸ r))) (sym (trans (cong (x ℤ.*_) (ZP.*-zeroˡ (zpow x (j ∸ suc r)))) (ZP.*-zeroʳ x)))
  ... | no ¬lt = trans (cong (λ e → (+ choose j (suc r)) ℤ.* zpow x e) (sym (sub j r (NP.≮⇒≥ ¬lt)))) (rearr x (+ choose j (suc r)) (zpow x (j ∸ suc r)))
    where
    sub : ∀ j r → suc r ≤ j → suc (j ∸ suc r) ≡ j ∸ r
    sub (suc j) zero (ℕ.s≤s le) = refl
    sub (suc (suc j)) (suc r) (ℕ.s≤s le) = sub (suc j) r le
    rearr : ∀ x B P → B ℤ.* (x ℤ.* P) ≡ x ℤ.* (B ℤ.* P)
    rearr = solve-∀

  s2-term : ∀ x j r c → (+ choose (suc j) (suc r)) ℤ.* zpow x (suc j ∸ suc r) ℤ.* c
    ≡ x ℤ.* ((+ choose j (suc r)) ℤ.* zpow x (j ∸ suc r) ℤ.* c) ℤ.+ (+ choose j r) ℤ.* zpow x (j ∸ r) ℤ.* c
  s2-term x j r c = trans (cong (ℤ._* c) (trans (cong (ℤ._* zpow x (j ∸ r)) (ZP.pos-+ (choose j r) (choose j (suc r)))) (split (+ choose j r) (+ choose j (suc r)) (zpow x (j ∸ r)))))
    (trans (cong (λ t → ((+ choose j r) ℤ.* zpow x (j ∸ r) ℤ.+ t) ℤ.* c) (pow-step x j r))
      (final (+ choose j r) (zpow x (j ∸ r)) x (+ choose j (suc r)) (zpow x (j ∸ suc r)) c))
    where
    split : ∀ a b P → (a ℤ.+ b) ℤ.* P ≡ a ℤ.* P ℤ.+ b ℤ.* P
    split = solve-∀
    final : ∀ a P x b Q c → (a ℤ.* P ℤ.+ x ℤ.* (b ℤ.* Q)) ℤ.* c ≡ x ℤ.* (b ℤ.* Q ℤ.* c) ℤ.+ a ℤ.* P ℤ.* c
    final = solve-∀

-- Shifting the start index by one (order r+1): the new sum is x·(same order) + (order r).
shift-successor : ∀ j r x f → hsum (suc r) (suc j) x f ≡ x ℤ.* hsum (suc r) j x f ℤ.+ hsum r j x f
shift-successor j r x [] = sym (cong (ℤ._+ + 0) (ZP.*-zeroʳ x))
shift-successor j r x (c ∷ f) = trans (cong₂ ℤ._+_ (s2-term x j r c) (shift-successor (suc j) r x f)) (comb x _ _ _ _)
  where comb : ∀ x (A B C D : ℤ) → (x ℤ.* A ℤ.+ B) ℤ.+ (x ℤ.* C ℤ.+ D) ≡ x ℤ.* (A ℤ.+ C) ℤ.+ (B ℤ.+ D)
        comb = solve-∀

------------------------------------------------------------------------
-- Taylor coefficients.

private
  zero-tail : ∀ k → B.coeff (+ 0 ∷ []) k ≡ + 0
  zero-tail zero = refl
  zero-tail (suc k) = refl

  -- coefficients of (x + X)·T.
  plus-coeff₀ : ∀ x (Tp : B.Poly) → B.coeff (T.plus x B.*ₚ Tp) 0 ≡ x ℤ.* B.coeff Tp 0 ℤ.+ (+ 0)
  plus-coeff₀ x Tp = B.coeff-*-cons x (+ 1 ∷ []) Tp 0

  plus-coeff₊ : ∀ x (Tp : B.Poly) k → B.coeff (T.plus x B.*ₚ Tp) (suc k) ≡ x ℤ.* B.coeff Tp (suc k) ℤ.+ B.coeff Tp k
  plus-coeff₊ x Tp k = trans (B.coeff-*-cons x (+ 1 ∷ []) Tp (suc k))
    (cong (λ t → x ℤ.* B.coeff Tp (suc k) ℤ.+ t) (trans (B.coeff-*-cons (+ 1) [] Tp k)
      (trans (cong (λ t → (+ 1) ℤ.* B.coeff Tp k ℤ.+ t) (zero-tail k))
        (trans (ZP.+-identityʳ _) (ZP.*-identityˡ (B.coeff Tp k))))))

-- The r-th coefficient of f(X + x) is Σ_j C(j,r) x^(j−r) c_j.
coeff-taylor : ∀ x f r → B.coeff (T.taylor x f) r ≡ hsum r 0 x f
coeff-taylor x [] r = refl
coeff-taylor x (c ∷ f) zero = trans (B.coeff-+ (B.const c) (T.plus x B.*ₚ T.compose f (T.plus x)) zero)
  (trans (cong (λ t → c ℤ.+ t) (plus-coeff₀ x (T.compose f (T.plus x))))
    (trans (cong (λ t → c ℤ.+ (x ℤ.* t ℤ.+ (+ 0))) (coeff-taylor x f zero))
      (trans (fin c x (hsum 0 0 x f)) (cong (λ t → (+ 1) ℤ.* (+ 1) ℤ.* c ℤ.+ t) (sym (shift-zero 0 x f))))))
  where fin : ∀ c x H → c ℤ.+ (x ℤ.* H ℤ.+ + 0) ≡ (+ 1) ℤ.* (+ 1) ℤ.* c ℤ.+ x ℤ.* H
        fin = solve-∀
coeff-taylor x (c ∷ f) (suc k) =
  trans (B.coeff-+ (B.const c) (T.plus x B.*ₚ T.compose f (T.plus x)) (suc k))
    (trans (cong (λ t → (+ 0) ℤ.+ t) (plus-coeff₊ x (T.compose f (T.plus x)) k))
      (trans (cong₂ (λ u v → (+ 0) ℤ.+ (x ℤ.* u ℤ.+ v)) (coeff-taylor x f (suc k)) (coeff-taylor x f k))
        (cong (λ t → (+ 0) ℤ.+ t) (sym (shift-successor 0 k x f)))))

------------------------------------------------------------------------
-- From coefficient vectors to Taylor coefficients and divisibility.

private
  hsum-tabulate : ∀ n j r x (c : Fin n → ℤ) → hsum r j x (tabulate c)
    ≡ sum (λ a → (+ choose (j ℕ.+ toℕ a) r) ℤ.* zpow x ((j ℕ.+ toℕ a) ∸ r) ℤ.* c a)
  hsum-tabulate zero j r x c = refl
  hsum-tabulate (suc n) j r x c = cong₂ ℤ._+_ (cong (λ e → (+ choose e r) ℤ.* zpow x (e ∸ r) ℤ.* c fz) (sym (NP.+-identityʳ j)))
    (trans (hsum-tabulate n (suc j) r x (λ a → c (fs a)))
      (sum-cong-≋ {n} (λ a → cong (λ e → (+ choose e r) ℤ.* zpow x (e ∸ r) ℤ.* c (fs a)) (sym (NP.+-suc j (toℕ a))))))

-- The r-th Taylor coefficient at x of the polynomial with coefficient vector c is the observation Σ_a M r a · c_a.
taylor-observation : ∀ {m n} x (c : Fin n → ℤ) (r : Fin m) →
  B.coeff (T.taylor x (tabulate c)) (toℕ r) ≡ sum (λ a → hasse-matrix m n x r a ℤ.* c a)
taylor-observation {m} {n} x c r = trans (coeff-taylor x (tabulate c) (toℕ r)) (hsum-tabulate n 0 (toℕ r) x c)

-- A kernel vector of the Hasse matrix gives (X − x)^m ∣ P, with an explicit quotient.
kernel⇒divides : ∀ {m n} x (c : Fin n → ℤ) →
  (∀ r → sum (λ a → hasse-matrix m n x r a ℤ.* c a) ≡ + 0) →
  T.pow (T.minus x) m B.∣ tabulate c
kernel⇒divides {m} {n} x c k = T.jet⇒divides x (tabulate c) m vanishes
  where
  vanishes : ∀ r → r < m → B.coeff (T.taylor x (tabulate c)) r ≡ + 0
  vanishes r r<m = trans (cong (B.coeff (T.taylor x (tabulate c))) (sym (Data.Fin.Properties.toℕ-fromℕ< r<m)))
    (trans (taylor-observation {m} {n} x c (Data.Fin.Base.fromℕ< r<m)) (k (Data.Fin.Base.fromℕ< r<m)))

import Data.Integer.Divisibility.Signed as ZD
open import Relation.Binary.PropositionalEquality using (_≢_)
open import Arithmetic.WeightedPolynomial using (vanishing-polynomial)
open import Arithmetic.WeightedKernel using (Kernel)

-- For m < n: a polynomial of degree < n with coefficients of gcd 1, supported on degrees ≤ t, divisible by (X − x)^m.
-- The quotient is `B._∣_.quotient` of the divisibility witness.
vanishing-divisible : ∀ {m n} x → m < n →
  ∃ λ t → Σ (Fin n → ℤ) λ c →
    (∀ d → (∀ a → d ZD.∣ c a) → d ZD.∣ + 1) × (∀ a → c a ≢ + 0 → toℕ a ≤ t) × (T.pow (T.minus x) m B.∣ tabulate c)
vanishing-divisible {m} {n} x m<n with vanishing-polynomial {m} {n} x m<n
... | t , k = t , Kernel.vector k , Kernel.no-common-divisor k , Kernel.supported k , kernel⇒divides {m} {n} x (Kernel.vector k) (Kernel.kernel k)
