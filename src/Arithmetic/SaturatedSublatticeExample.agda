{-# OPTIONS --safe --without-K #-}
-- The axes of ℤ²: F = ℤe₁ and G = ℤe₂. Their sum has rank 2, their intersection rank 0, and rank additivity holds.
-- The ranks are computed from the constructions of `Arithmetic.SaturatedSublattice`; the check `refl` is regression
-- evidence that the operations compute, not an additional theorem.
module Arithmetic.SaturatedSublatticeExample where

open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin; zero; suc)
import Data.Integer.Properties as ZP
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Algebra.Bundles using (CommutativeRing)
open import Matrix.Base (CommutativeRing.semiring ZP.+-*-commutativeRing)
open import Arithmetic.SaturatedSublattice

axis : Fin 2 → Sat 2
axis k = sat 1 (λ i _ → I i k) (λ _ j → I k j) (ret k)
  where
  ret : ∀ k → (λ (_ : Fin 1) (j : Fin 2) → I k j) · (λ i (_ : Fin 1) → I i k) ≋ I
  ret zero zero zero = refl
  ret (suc zero) zero zero = refl

rank-sum : Sat.rank (Ops.join-sat (axis zero) (axis (suc zero))) ≡ 2
rank-sum = refl

rank-meet : Sat.rank (Ops.meet-sat (axis zero) (axis (suc zero))) ≡ 0
rank-meet = refl
