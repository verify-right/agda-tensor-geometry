{-# OPTIONS --safe --without-K #-}
-- Count the input classes with the same output as an arbitrary input X.
open import Data.Nat.Base using (ℕ; suc; _^_; _∸_; _⊓_; _+_; _*_)
open import Data.Nat.Primality using (Prime)
module Arithmetic.SmithFibre (q : ℕ) (prime : Prime (suc (suc q))) (k : ℕ) where

open import Data.Integer.Base using (+_)
import Data.Integer.Properties as Z
import Data.Nat.Properties as N
open import Algebra.Properties.CommutativeSemigroup N.+-commutativeSemigroup using (medial)
open import Data.Fin.Base using (zero)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; subst; trans; cong; cong₂)
open import Algebra.Bundles using (CommutativeRing)
open import Matrix.Base (CommutativeRing.semiring Z.+-*-commutativeRing)
open import Integer.Smith using (Smith; no-rows; no-cols; zeros; pivot; Result; smith)
open import NumberTheory.Valuation q using (p; factorize; exponent)
open import Arithmetic.PrimePowerImage q prime using (period; zero-period)
open import Arithmetic.Profile using (excess)
open import Arithmetic.SmithImage q prime using (valuations)
open import Arithmetic.ScalarFibre using (enumerate)
import Arithmetic.MatrixFibre (+ (p ^ k)) as F
open import Arithmetic.MatrixImage (+ (p ^ k)) using (module Column)

private
  v : ℕ → ℕ
  v d = exponent (factorize (suc d))

  free : ∀ {m n} {D : Matrix m n} → D ≋ O → ∀ X → F.Fibre D X (p ^ (n * k))
  free {n = n} {D} e X = subst (F.Fibre D X)
    (trans (N.^-*-assoc p k n) (cong (p ^_) (N.*-comm k n)))
    (F.zero-block X e (enumerate {d = + 0} {h = 1} {r = p ^ k} {{_}} {{N.m^n≢0 p k}}
      (sym (Z.*-identityʳ _)) (zero-period k)))

-- Each unused column contributes k. A pivot of valuation a contributes min(a,k).
fibre-length : ∀ {m n} {D : Matrix m n} → Smith D → ℕ
fibre-length {n = n} (no-rows _) = n * k
fibre-length (no-cols _) = 0
fibre-length {n = n} (zeros _ _) = n * k
fibre-length (pivot d D e dv s) = (v d ⊓ k) + fibre-length s

diagonal : ∀ {m n} {D : Matrix m n} (s : Smith D) X → F.Fibre D X (p ^ fibre-length s)
diagonal (no-rows D) = free {D = D} (λ ())
diagonal (no-cols D) = free {D = D} (λ i ())
diagonal (zeros D e) = free e
diagonal {D = A} (pivot d D e dv s) X =
  subst (F.Fibre A X) (sym (N.^-distribˡ-+-* p a (fibre-length s)))
    (F.pivot (+ suc d) D X e
      (enumerate {d = + suc d} {h = p ^ b} {r = p ^ a} {{N.m^n≢0 p b}} {{N.m^n≢0 p a}}
        (trans (cong +_ (trans (cong (p ^_) (sym (N.m⊓n+n∸m≡n (v d) k))) (N.^-distribˡ-+-* p a b)))
          (Z.pos-* (p ^ a) (p ^ b)))
        (period (+ suc d) (factorize (suc d)) k) (X zero zero))
      (diagonal s (Column.tail X)))
  where
  a = v d ⊓ k
  b = k ∸ v d

balance : ∀ {m n} {D : Matrix m n} (s : Smith D) →
  fibre-length s + excess (valuations s) k ≡ n * k
balance (no-rows _) = N.+-identityʳ _
balance (no-cols _) = refl
balance (zeros _ _) = N.+-identityʳ _
balance (pivot d D e dv s) = trans (medial (v d ⊓ k) (fibre-length s) (k ∸ v d) (excess (valuations s) k))
  (cong₂ _+_ (N.m⊓n+n∸m≡n (v d) k) (balance s))

image-times-fibre : ∀ {m n} {D : Matrix m n} (s : Smith D) →
  (p ^ excess (valuations s) k) * (p ^ fibre-length s) ≡ (p ^ k) ^ n
image-times-fibre {n = n} s = trans (N.*-comm (p ^ excess (valuations s) k) (p ^ fibre-length s))
  (trans (sym (N.^-distribˡ-+-* p (fibre-length s) (excess (valuations s) k)))
    (trans (cong (p ^_) (trans (balance s) (N.*-comm n k))) (sym (N.^-*-assoc p k n))))

fibre-count : ∀ {m n} {A : Matrix m n} (r : Result A) X →
  F.Fibre A X (p ^ ((n * k) ∸ excess (valuations (Result.normal r)) k))
fibre-count {A = A} r X = subst (F.Fibre A X)
  (cong (p ^_) (trans (sym (N.m+n∸n≡m (fibre-length s) b)) (cong (_∸ b) (balance s))))
  (F.transport (Result.equivalent r) X (diagonal s _))
  where
  s = Result.normal r
  b = excess (valuations s) k

smith-fibre : ∀ {m n} (A : Matrix m n) X →
  F.Fibre A X (p ^ ((n * k) ∸ excess (valuations (Result.normal (smith A))) k))
smith-fibre A = fibre-count (smith A)
