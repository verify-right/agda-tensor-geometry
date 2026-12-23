{-# OPTIONS --safe --without-K #-}
-- Divisors of all k-minors are monotone under multiplication and invariant under equivalence.
--
-- Over a commutative ring, a k × k minor of P·A·Q is the determinant of (rows of P)·A·(columns of Q), a k × m matrix
-- times A times an n × k matrix. `Algebra.SmithDivisors.transport` shows that a common divisor d of the k-minors of A
-- divides this determinant. Hence
--   * `sandwich`: d divides every k-minor of A  ⇒  d divides every k-minor of P·A·Q, for P, Q of any compatible shape;
--   * `equivalent`: the common divisors of the k-minors are the same for equivalent matrices (U·A·V = B, U and V
--     invertible), by applying `sandwich` to B = U·A·V and to A = U⁻¹·B·V⁻¹.
-- Over ℤ this restates part of `Arithmetic.SmithProduct`; here no Smith form and no divisibility chain is used.
-- Reference: F. R. Gantmacher, The Theory of Matrices, Vol. 1, Ch. I §2 (Binet–Cauchy) and Ch. VI §3.
open import Algebra.Bundles using (CommutativeRing)
module Algebra.MinorMonotone {c ℓ} (R : CommutativeRing c ℓ) where

open CommutativeRing R hiding (zero)
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Matrix.Base semiring using (Matrix; _·_; ·-assoc)
open import Matrix.Determinant R using (det-cong)
open import Matrix.Equivalence R using (Equivalent; eq-sym; left-factor; right-factor; certificate)
open import Algebra.SmithDivisors R using (Divides; transport)
import Algebra.SmithShape R as S
open S using (_∥_)

sandwich : ∀ {m n p q k d} {A : Matrix m n} (P : Matrix p m) (Q : Matrix n q) →
  Divides A k d → Divides (P · A · Q) k d
sandwich {A = A} P Q h i j = S.∥-cong
  (det-cong (λ u v → sym (·-assoc P A Q (i u) (j v))))
  (transport {A = A} h (λ u x → P (i u) x) (λ y v → Q y (j v)))

equivalent : ∀ {m n k d} {A B : Matrix m n} → Equivalent A B → Divides A k d → Divides B k d
equivalent {A = A} {B} e h i j = S.∥-cong (det-cong (λ u v → certificate e (i u) (j v)))
  (sandwich (left-factor e) (right-factor e) h i j)
