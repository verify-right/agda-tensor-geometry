{-# OPTIONS --safe --without-K #-}
-- Exact kernel identity for n×n integer matrices modulo p^k.
-- With ker A ∩ im B counted by classes modulo p^k (`Arithmetic.FibreIntersection.Inter`), and
-- K(A) = log_p #ker(A mod p^k) as in `Arithmetic.SmithKernelDefect`,
--     #ker(A·B) = #(ker A ∩ im B) · #ker B,
-- so K(A·B) = K(B) + log_p #(ker A ∩ im B) when the intersection has p^e classes.
-- The canonical correction c(A,B) = K(A) + K(B) ∸ K(A·B) of `Arithmetic.DefectSubadditive` is then
-- log_p of the index of ker A ∩ im B in ker A:
--     #(ker A ∩ im B) · p^c(A,B) = #ker A.
-- (It is not log_p #(ker A ∩ im B): that quantity is K(A·B) − K(B).)
open import Data.Nat.Base using (ℕ; suc; _+_; _*_; _^_; _≤_; _<_; s≤s; z≤n)
open import Data.Nat.Primality using (Prime)
module Arithmetic.SmithKernelIdentity (q : ℕ) (prime : Prime (suc (suc q))) (k : ℕ) (n : ℕ) where

open import Data.Integer.Base using (+_)
import Data.Integer.Properties as Z
import Data.Nat.Properties as N
open import Data.Nat.Base using (NonZero; >-nonZero)
open import Data.Nat.Tactic.RingSolver using (solve-∀)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong)
open import Algebra.Bundles using (CommutativeRing)
open import Matrix.Base (CommutativeRing.semiring Z.+-*-commutativeRing)
open import NumberTheory.Valuation q using (p)
open import Arithmetic.SmithKernelDefect q prime k n
open import Arithmetic.DefectSubadditive using (corr)
open import Arithmetic.DefectExactLawCore using (exact)
import Arithmetic.FibreIntersection (+ (p ^ k)) as FI
open import Arithmetic.MatrixFibre (+ (p ^ k)) using (Classes)

-- #ker(A·B) = #(ker A ∩ im B) · #ker B.
kernel-count : ∀ A B {ri} → Classes (FI.Inter A B) ri → p ^ K (A · B) ≡ ri * p ^ K B
kernel-count A B C = FI.Exact.count-exact A B (fibre (A · B) O) C (fibre B)

private
  p>1 : 1 < p
  p>1 = s≤s (s≤s z≤n)

  ^-injective : ∀ {a b} → p ^ a ≡ p ^ b → a ≡ b
  ^-injective {a} {b} h = N.≤-antisym (rev a b (N.≤-reflexive h)) (rev b a (N.≤-reflexive (sym h)))
    where
    rev : ∀ a b → p ^ a ≤ p ^ b → a ≤ b
    rev a b h = N.≮⇒≥ λ b<a → N.<⇒≱ (N.^-monoʳ-< p p>1 b<a) h

  instance _ : NonZero p
           _ = >-nonZero (N.<-trans (s≤s z≤n) p>1)

  nz : ∀ x → NonZero (p ^ x)
  nz x = N.m^n≢0 p x

  shuffle : ∀ r c b → (r * c) * b ≡ (r * b) * c
  shuffle = solve-∀

-- When the intersection has p^e classes: K(A·B) = e + K(B).
kernel-exponent : ∀ A B {e} → Classes (FI.Inter A B) (p ^ e) → K (A · B) ≡ e + K B
kernel-exponent A B {e} C = ^-injective
  (trans (kernel-count A B C) (sym (N.^-distribˡ-+-* p e (K B))))

-- #(ker A ∩ im B) · p^c(A,B) = #ker A.
correction-index : ∀ A B {ri} → Classes (FI.Inter A B) ri →
  ri * p ^ corr _·_ K K-subadditive A B ≡ p ^ K A
correction-index A B {ri} C = N.*-cancelʳ-≡ _ _ (p ^ K B)
  (trans (shuffle ri (p ^ c) (p ^ K B))
    (trans (cong (_* p ^ c) (sym (kernel-count A B C))) step))
  where
  instance _ = nz (K B)
  c = corr _·_ K K-subadditive A B
  step : p ^ K (A · B) * p ^ c ≡ p ^ K A * p ^ K B
  step = trans (sym (N.^-distribˡ-+-* p (K (A · B)) c)) (trans (cong (p ^_) (exact (K-law A B))) (N.^-distribˡ-+-* p (K A) (K B)))
