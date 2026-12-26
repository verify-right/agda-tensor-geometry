{-# OPTIONS --safe --without-K #-}
-- K_k(A) = log_p #ker(A mod p^k) for n×n integer matrices, subadditive under matrix product:
--     K_k(A·B) ≤ K_k(A) + K_k(B),
-- an instance of `Arithmetic.DefectSubadditive`.
-- K_k(A) is the fibre length of a Smith normal form of A (`Arithmetic.SmithFibre.fibre-length`); it does not
-- depend on the chosen form because class counts are determined by the fibre (`fibre-count-unique`).
open import Data.Nat.Base using (ℕ; suc; _+_; _*_; _^_; _≤_; _<_; s≤s; z≤n)
open import Data.Nat.Primality using (Prime)
module Arithmetic.SmithKernelDefect (q : ℕ) (prime : Prime (suc (suc q))) (k : ℕ) (n : ℕ) where

open import Data.Integer.Base using (+_)
import Data.Integer.Properties as Z
import Data.Nat.Properties as N
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; subst)
open import Algebra.Bundles using (CommutativeRing)
open import Matrix.Base (CommutativeRing.semiring Z.+-*-commutativeRing)
open import Integer.Smith using (Result; smith)
open import NumberTheory.Valuation q using (p)
open import Arithmetic.SmithFibre q prime k using (fibre-length; diagonal)
import Arithmetic.MatrixFibre (+ (p ^ k)) as F
import Arithmetic.FibreComposition (+ (p ^ k)) as C
open import Arithmetic.DefectSubadditive using (Subadditive; corr; corr-law; corr-assoc)
open import Arithmetic.DefectExactLawCore using (ExactLaw)

Mat : Set
Mat = Matrix n n

-- K_k(A) = log_p #ker(A mod p^k), computed from the Smith normal form of A.
K : Mat → ℕ
K A = fibre-length (Result.normal (smith A))

-- Every fibre of A has p^K(A) classes.
fibre : ∀ A X → F.Fibre A X (p ^ K A)
fibre A X = F.transport (Result.equivalent (smith A)) X (diagonal (Result.normal (smith A)) _)

private
  p>1 : 1 < p
  p>1 = s≤s (s≤s z≤n)

  -- p^a ≤ p^b ⇒ a ≤ b, as 1 < p.
  ^-reflects : ∀ a b → p ^ a ≤ p ^ b → a ≤ b
  ^-reflects a b h = N.≮⇒≥ λ b<a → N.<⇒≱ (N.^-monoʳ-< p p>1 b<a) h

-- Matrices equal entrywise have the same defect.
K-cong : ∀ {A A′} → A ≋ A′ → K A ≡ K A′
K-cong {A} {A′} e = N.≤-antisym
  (^-reflects _ _ (N.≤-reflexive (C.fibre-count-unique O e (fibre A O) (fibre A′ O))))
  (^-reflects _ _ (N.≤-reflexive (C.fibre-count-unique O (≋-sym e) (fibre A′ O) (fibre A O))))

-- Kernel counting: #ker(AB) ≤ #ker(A)·#ker(B).
K-subadditive : Subadditive _·_ K
K-subadditive A B = ^-reflects (K (A · B)) (K A + K B)
  (subst (p ^ K (A · B) ≤_) (sym (N.^-distribˡ-+-* p (K A) (K B)))
    (C.Count.count-≤ A B O (fibre A (B · O)) (fibre B) (fibre (A · B) O)))

-- The exact law  K(AB) + c(A,B) ≡ K(A) + K(B), with canonical correction c.
K-law : ∀ A B → ExactLaw (K (A · B)) (corr _·_ K K-subadditive A B) (K A) (K B)
K-law = corr-law _·_ K K-subadditive

K-assoc : ∀ A B D → corr _·_ K K-subadditive A (B · D) + corr _·_ K K-subadditive B D
  ≡ corr _·_ K K-subadditive (A · B) D + corr _·_ K K-subadditive A B
K-assoc = corr-assoc _·_ K K-subadditive (λ A B D → K-cong (≋-sym (·-assoc A B D)))
