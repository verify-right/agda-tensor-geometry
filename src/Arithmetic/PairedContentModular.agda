{-# OPTIONS --safe --without-K #-}
-- Formula (6.2) over ℤ/p^h, h ≥ 1: p ∤ D_j exactly when T_w restricts to Δ_j (`content-restricts`,
-- `restricts-content` of `Arithmetic.PairedContentRestriction`). The case h = 1 is the field F_p.
-- Source: M. Tomov, Arithmetic tensor geometry and algebraic topology, Theorem 6.1,
-- https://hexagonmath.org/pdf/2612.06018v1 .
open import Data.Nat.Base using (ℕ; suc; _^_)
open import Data.Nat.Primality using (Prime)
module Arithmetic.PairedContentModular (p : ℕ) (pp : Prime p) (h : ℕ) where

open import Data.Nat.Base using (_*_)
import Data.Nat.Divisibility as ND
import Data.Nat.Coprimality as Coprime
open import Data.Nat.Primality using (prime⇒irreducible; ¬prime[1])
open import Data.Fin.Base using (Fin)
open import Data.Integer.Base as ℤ using (ℤ; +_; ∣_∣; 0ℤ; 1ℤ)
import Data.Integer.Properties as Z
open import Data.Integer.Divisibility.Signed using (_∣_; divides; _∣?_; ∣ᵤ⇒∣; ∣⇒∣ᵤ; ∣m∣n⇒∣m+n; ∣m⇒∣-m; ∣m⇒∣m*n; ∣-refl; ∣-trans)
open import Data.Product.Base using (Σ-syntax; _,_; proj₁; proj₂)
open import Data.Sum.Base using (inj₁; inj₂)
open import Data.Empty using (⊥-elim)
open import Relation.Nullary using (Dec; yes; no; ¬_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst)
open import Algebra.Bundles using (CommutativeRing)
import Polynomial.IntegerSolver Z.+-*-commutativeRing as S
open S using (_:=_; _:+_; _:-_; _:*_; :-_; con)
open import Matrix.Base (CommutativeRing.semiring Z.+-*-commutativeRing) using (Matrix)
open import Integer.Bezout using (Bezout; bezout-of)
open import Arithmetic.PairedContentFormula using (module Content)

private
  P : ℕ
  P = p ^ suc h

open import Arithmetic.IntegerModRing (+ P) using (ℤmod; lift)

private
  module R = CommutativeRing ℤmod

open import Arithmetic.PairedContent ℤmod using () renaming (_∣_ to _∣R_)
open import Algebra.Morphism.Structures using (IsRingHomomorphism)

private
  identity : IsRingHomomorphism (CommutativeRing.rawRing Z.+-*-commutativeRing) R.rawRing (λ z → z)
  identity = record
    { isSemiringHomomorphism = record
      { isNearSemiringHomomorphism = record
        { +-isMonoidHomomorphism = record
          { isMagmaHomomorphism = record
            { isRelHomomorphism = record { cong = lift } ; homo = λ x y → R.refl {x ℤ.+ y} }
          ; ε-homo = R.refl {0ℤ} }
        ; *-homo = λ x y → R.refl {x ℤ.* y} }
      ; 1#-homo = R.refl {1ℤ} }
    ; -‿homo = λ x → R.refl {ℤ.- x} }

open import Arithmetic.PairedContentRestriction ℤmod (λ z → z) identity as Generic using ()

private
  -- A divisor of p^h that p does not divide is 1.
  power-divisor : ∀ d n → ¬ (p ND.∣ d) → d ND.∣ p ^ n → d ≡ 1
  power-divisor d ℕ.zero _ e = ND.∣1⇒≡1 e
  power-divisor d (suc n) nd e = power-divisor d n nd (Coprime.coprime-divisor coprime e)
    where
    coprime : Coprime.Coprime d p
    coprime (c∣d , c∣p) with prime⇒irreducible pp c∣p
    ... | inj₁ one = one
    ... | inj₂ refl = ⊥-elim (nd c∣d)

  inverse : ∀ z → ¬ (p ND.∣ ∣ z ∣) → Σ[ u ∈ ℤ ] R._≈_ (u ℤ.* z) 1ℤ
  inverse z nd = s , divides (ℤ.- t) (eq unit)
    where
    open Bezout (bezout-of z (+ P))
    g∣z : gcd ND.∣ ∣ z ∣
    g∣z = ND.divides ∣ a′ ∣ (trans (cong ∣_∣ a≡) (trans (Z.abs-* (+ gcd) a′) (ℕP.*-comm gcd ∣ a′ ∣)))
      where import Data.Nat.Properties as ℕP
    g∣P : gcd ND.∣ P
    g∣P = ND.divides ∣ b′ ∣ (trans (cong ∣_∣ b≡) (trans (Z.abs-* (+ gcd) b′) (ℕP.*-comm gcd ∣ b′ ∣)))
      where import Data.Nat.Properties as ℕP
    g≡1 : gcd ≡ 1
    g≡1 = power-divisor gcd (suc h) (λ d → nd (ND.∣-trans d g∣z)) g∣P
    z≡ : z ≡ a′
    z≡ = trans a≡ (trans (cong (λ g → + g ℤ.* a′) g≡1) (Z.*-identityˡ a′))
    P≡ : + P ≡ b′
    P≡ = trans b≡ (trans (cong (λ g → + g ℤ.* b′) g≡1) (Z.*-identityˡ b′))
    eq : s ℤ.* a′ ℤ.+ t ℤ.* b′ ≡ 1ℤ → s ℤ.* z ℤ.- 1ℤ ≡ ℤ.- t ℤ.* + P
    eq u = trans (cong (λ one → s ℤ.* z ℤ.- one) (sym (trans (cong₂ (λ x y → s ℤ.* x ℤ.+ t ℤ.* y) z≡ P≡) u)))
      (S.solve 4 (λ s z t P → s :* z :- (s :* z :+ t :* P) := (:- t) :* P) refl s z t (+ P))

  p∣P : + p ∣ + P
  p∣P = ∣ᵤ⇒∣ {+ p} {+ P} (ND.m∣m*n (p ^ h))

  -- Divisibility by p in ℤ/p^h is divisibility by p in ℤ.
  from : ∀ x → (+ p) ∣R x → + p ∣ x
  from x (q , e) = subst (+ p ∣_) (S.solve 2 (λ a x → :- (a :- x) :+ a := x) refl (+ p ℤ.* q) x)
    (∣m∣n⇒∣m+n (∣m⇒∣-m (∣-trans p∣P e)) (∣m⇒∣m*n q ∣-refl))

  to : ∀ x → + p ∣ x → (+ p) ∣R x
  to x (divides q e) = q , lift (trans (Z.*-comm (+ p) q) (sym e))

  divisible? : ∀ x → Dec ((+ p) ∣R x)
  divisible? x with + p ∣? x
  ... | yes d = yes (to x d)
  ... | no nd = no λ d → nd (from x d)

  nonunit : ¬ ((+ p) ∣R 1ℤ)
  nonunit d = ¬prime[1] (subst Prime (ND.∣1⇒≡1 (∣⇒∣ᵤ (from 1ℤ d))) pp)

module _ {dA dB k : ℕ} (A : Matrix dA k) (B : Matrix dB k) (w : Fin k → ℤ) (j : ℕ) where

  content-restricts = Generic.content-restricts p pp inverse divisible? nonunit A B w j

  restricts-content = Generic.restricts-content p pp inverse divisible? nonunit A B w j
