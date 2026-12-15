{-# OPTIONS --safe --without-K #-}
-- Weighted polynomial elimination, smallest instance: a nonzero integer polynomial of low degree that vanishes
-- to high order at a point.
--
-- A polynomial P = Σ_{a<n} c_a X^a over ℤ has Hasse derivative of order r at x
--     H_r P (x) = Σ_a C(a,r) · x^(a−r) · c_a        (`hasse`),
-- a sum over the monomials with a ≥ r. The matrix M r a = C(a,r)·x^(a−r) is triangular for the weights
-- σ a = a (degree) and τ r = r (order): M r a ≠ 0 ⇒ r ≤ a. With ω constant, `Arithmetic.WeightedKernel.weighted-kernel`
-- applies whenever there are fewer observed orders than monomials, and returns a cutoff degree t, a vector c with
-- no common divisor other than ±1, support on degrees ≤ t, and H_r P (x) = 0 for every observed order r.
-- The kernel equations are the vanishing certificate. That H_r is the r-th Taylor coefficient of P at x (so that the
-- certificate means divisibility by (X−x)^m) is not proved here.
module Arithmetic.WeightedPolynomial where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _≤_; _<_; s≤s; z≤n)
import Data.Nat.Properties as NP
open import Data.Fin.Base using (Fin; toℕ)
open import Data.Fin.Properties using (toℕ<n)
open import Data.Empty using (⊥-elim)
open import Relation.Nullary using (yes; no)
open import Data.Integer.Base as ℤ using (ℤ; +_)
import Data.Integer.Properties as ZP
open import Data.Product.Base using (∃; _×_; _,_; Σ)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong; subst₂)
open import Algebra.Bundles using (CommutativeRing)
open import Matrix.Base (CommutativeRing.semiring ZP.+-*-commutativeRing) using (Matrix; sum)
open import Arithmetic.GhostLift using (zpow)
open import Arithmetic.DeterminantBudget using (sumN)
open import Arithmetic.WeightedCutoff using (sumN-const)
open import Arithmetic.WeightedKernel using (weighted-kernel; Kernel)

-- Pascal's rule: C(a,0) = 1, C(0,r+1) = 0, C(a+1,r+1) = C(a,r) + C(a,r+1).
choose : ℕ → ℕ → ℕ
choose a zero = 1
choose zero (suc r) = 0
choose (suc a) (suc r) = choose a r ℕ.+ choose a (suc r)

choose-zero : ∀ a r → a < r → choose a r ≡ 0
choose-zero zero (suc r) _ = refl
choose-zero (suc a) (suc r) (s≤s lt) = trans (cong₂′ (choose-zero a r lt) (choose-zero a (suc r) (NP.m<n⇒m<1+n lt))) refl
  where cong₂′ : ∀ {x y u v : ℕ} → x ≡ y → u ≡ v → x ℕ.+ u ≡ y ℕ.+ v
        cong₂′ refl refl = refl

-- The Hasse observation matrix at x: rows are orders r < m, columns monomials a < n.
hasse-matrix : ∀ m n → ℤ → Matrix m n
hasse-matrix m n x r a = + (choose (toℕ a) (toℕ r)) ℤ.* zpow x (toℕ a ℕ.∸ toℕ r)

-- Triangular support for the weights σ a = a, τ r = r.
hasse-support : ∀ {m n} x (r : Fin m) (a : Fin n) → hasse-matrix m n x r a ≢ + 0 → toℕ r ≤ toℕ a
hasse-support x r a nz with toℕ r NP.≤? toℕ a
... | yes le = le
... | no ¬le = ⊥-elim (nz (trans (cong (ℤ._* zpow x (toℕ a ℕ.∸ toℕ r)) (cong +_ (choose-zero (toℕ a) (toℕ r) (NP.≰⇒> ¬le)))) refl))

-- Fewer observed orders m than monomials n: a nonzero polynomial of degree ≤ t vanishing at x to the observed orders.
vanishing-polynomial : ∀ {m n} x → m < n →
  ∃ λ t → Kernel (hasse-matrix m n x) toℕ toℕ t
vanishing-polynomial {m} {n} x m<n with
  weighted-kernel (hasse-matrix m n x) toℕ toℕ (hasse-support x) (λ _ → 1) n (λ _ _ → NP.≤-refl)
    (λ a → NP.<⇒≤ (toℕ<n a)) (λ r → NP.<⇒≤ (NP.<-trans (toℕ<n r) m<n)) mass
  where
  mass : sumN {m} (λ _ → 1) < sumN {n} (λ _ → 1)
  mass = subst₂ _<_ (sym (sumN-const m 1)) (sym (sumN-const n 1)) (subst₂ _<_ (sym (NP.*-identityʳ m)) (sym (NP.*-identityʳ n)) m<n)
... | t , _ , _ , k = t , k
