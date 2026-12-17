{-# OPTIONS --safe --without-K #-}
-- Separate the loss from nonunit pivots from the free input coordinates.
module Arithmetic.SmithDefect where

open import Data.Nat.Base using (ℕ; zero; suc; _+_; _*_; _^_; _∸_; _⊓_; _≤_)
import Data.Nat.Properties as N
open import Data.Nat.Primality using (Prime)
open import Data.List.Base using (List; []; _∷_; length)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst)
open import Algebra.Properties.CommutativeSemigroup N.+-commutativeSemigroup using (medial)
open import Arithmetic.SaturationDefect using (ssum; truncated-defect; length-defect; residue-defect)
open import Arithmetic.Profile using (excess)
open import Data.Integer.Base using (+_)
import Data.Integer.Properties as Z
open import Algebra.Bundles using (CommutativeRing)
open import Matrix.Base (CommutativeRing.semiring Z.+-*-commutativeRing)
open import Integer.Smith using (Smith; no-rows; no-cols; zeros; pivot; Result)
import Arithmetic.SmithImage
import Arithmetic.SmithFibre
import Arithmetic.MatrixFibre
import NumberTheory.Valuation

-- Only indices below length a occur in the sum.
entry : List ℕ → ℕ → ℕ
entry [] _ = 0
entry (x ∷ xs) zero = x
entry (x ∷ xs) (suc i) = entry xs i

loss : List ℕ → ℕ → ℕ
loss a k = truncated-defect k (length a) (entry a)

private
  shift : ∀ n f → ssum (suc n) f ≡ f 0 + ssum n (λ i → f (suc i))
  shift zero f = refl
  shift (suc n) f = trans (cong (λ t → f (suc n) + t) (shift n f))
    (swap (f (suc n)) (f 0) (ssum n (λ i → f (suc i))))
    where
    swap : ∀ a b c → a + (b + c) ≡ b + (a + c)
    swap a b c = trans (sym (N.+-assoc a b c))
      (trans (cong (_+ c) (N.+-comm a b)) (N.+-assoc b a c))

loss-cons : ∀ x xs k → loss (x ∷ xs) k ≡ x ⊓ k + loss xs k
loss-cons x xs k = trans (shift (length xs) (λ i → k ⊓ entry (x ∷ xs) i))
  (cong (_+ loss xs k) (N.⊓-comm k x))

loss-balance : ∀ a k → loss a k + excess a k ≡ length a * k
loss-balance [] k = refl
loss-balance (x ∷ xs) k = trans (cong (_+ excess (x ∷ xs) k) (loss-cons x xs k))
  (trans (medial (x ⊓ k) (loss xs k) (k ∸ x) (excess xs k))
    (cong₂ _+_ (N.m⊓n+n∸m≡n x k) (loss-balance xs k)))

loss-at-one : ∀ a → loss a 1 ≡ residue-defect (length a) (entry a)
loss-at-one a = go (length a) (entry a)
  where
  go : ∀ n f → truncated-defect 1 n f ≡ residue-defect n f
  go zero f = refl
  go (suc n) f = cong₂ _+_ (one (f n)) (go n f)
    where
    one : ∀ x → 1 ⊓ x ≡ Arithmetic.SaturationDefect.residue x
    one zero = refl
    one (suc x) = refl

stable : ∀ a k → (∀ i → entry a i ≤ k) → loss a k ≡ length-defect (length a) (entry a)
stable a k bound = go (length a)
  where
  go : ∀ n → truncated-defect k n (entry a) ≡ length-defect n (entry a)
  go zero = refl
  go (suc n) = cong₂ _+_ (N.m≥n⇒m⊓n≡n (bound n)) (go n)

module At (q : ℕ) (prime : Prime (suc (suc q))) (k : ℕ) where
  open NumberTheory.Valuation q using (p; exponent; factorize)
  open Arithmetic.SmithImage q prime using (valuations)
  open Arithmetic.SmithFibre q prime k using (fibre-length; diagonal)
  open Arithmetic.MatrixFibre (+ (p ^ k)) using (Fibre; transport)

  split : ∀ {m n} {D : Matrix m n} (s : Smith D) →
    fibre-length s ≡ loss (valuations s) k + (n ∸ length (valuations s)) * k
  split (no-rows _) = refl
  split (no-cols _) = refl
  split (zeros _ _) = refl
  split {n = suc n} (pivot d D e dv s) =
    trans (cong (λ t → x ⊓ k + t) (split s))
      (trans (sym (N.+-assoc (x ⊓ k) (loss a k) b)) (cong (_+ b) (sym (loss-cons x a k))))
    where
    x = exponent (factorize (suc d))
    a = valuations s
    b = (n ∸ length a) * k

  fibre-by-defect : ∀ {m n} {A : Matrix m n} (r : Result A) X →
    let a = valuations (Result.normal r) in
    Fibre A X (p ^ loss a k * (p ^ k) ^ (n ∸ length a))
  fibre-by-defect {n = n} {A} r X = subst (Fibre A X)
    (trans (cong (p ^_) (split s))
      (trans (N.^-distribˡ-+-* p (loss a k) (b * k))
        (cong (p ^ loss a k *_) (trans (cong (p ^_) (N.*-comm b k)) (sym (N.^-*-assoc p k b))))))
    (transport (Result.equivalent r) X (diagonal s _))
    where
    s = Result.normal r
    a = valuations s
    b = n ∸ length a

-- The stabilized defect is the prime valuation of the actual index.
module LocalIndex (q : ℕ) (prime : Prime (suc (suc q))) where
  open NumberTheory.Valuation q using (Factorization; factorization; factorize; exponent; exponent-unique; multiply)
  open Arithmetic.SmithImage q prime using (valuations)
  open import Arithmetic.MatrixIndex using (index; smith-order)
  open import Arithmetic.IndexCorrection q prime using (local-length)
  open import Data.Nat.Divisibility using (∣1⇒≡1)
  open import Data.Empty using (⊥)
  open import Group.ExactIndex using (positive)

  private
    one : Factorization 1
    one = factorization 0 1 refl λ h → impossible (∣1⇒≡1 h)
      where
      impossible : suc (suc q) ≡ 1 → ⊥
      impossible ()

    factors : ∀ {m n} {D : Matrix m n} (s : Smith D) → Factorization (index s)
    factors (no-rows _) = one
    factors (no-cols _) = one
    factors (zeros _ _) = one
    factors (pivot d D e dv s) = multiply prime (factorize (suc d)) (factors s)

  exponent-sum : ∀ {m n} {D : Matrix m n} (s : Smith D) →
    let a = valuations s in length-defect (length a) (entry a) ≡ exponent (factors s)
  exponent-sum (no-rows _) = refl
  exponent-sum (no-cols _) = refl
  exponent-sum (zeros _ _) = refl
  exponent-sum (pivot d D e dv s) =
    trans (shift (length (valuations s)) (entry (x ∷ valuations s)))
      (cong (λ y → x + y) (exponent-sum s))
    where x = exponent (factorize (suc d))

  stable-index : ∀ {m n} {A : Matrix m n} (r : Result A) k →
    let a = valuations (Result.normal r) in
    (∀ i → entry a i ≤ k) → loss a k ≡ local-length (smith-order r)
  stable-index r k bound = trans (stable (valuations s) k bound)
    (trans (exponent-sum s)
      (exponent-unique (factors s) (factorize (index s) {{positive (smith-order r)}})))
    where s = Result.normal r
