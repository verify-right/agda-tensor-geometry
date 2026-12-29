{-# OPTIONS --safe --without-K #-}
-- The restriction order on tensors is a Strassen preorder (Strassen 1988, "The asymptotic spectrum of
-- tensors", §2; https://doi.org/10.1515/crll.1988.384.102) on the semiring of order-3 tensors
-- over a nontrivial commutative ring, with S ≲ T when T restricts to S.
--
--   * add and mul are monotone: direct sum and Kronecker product respect restriction;
--   * natCast n is the unit tensor ⟨n⟩, up to restriction equivalence;
--   * natCast reflects ≤ by the determinant argument in `Arithmetic.TensorStrassenReflect`;
--   * every tensor of shape a×b×c is below natCast (a·b) (slice decomposition).
-- No field inversion, decidable restriction, quotient or function extensionality is used.
open import Algebra.Bundles using (CommutativeRing)
open import Relation.Nullary using (¬_)
module Arithmetic.TensorStrassen {c ℓ} (R : CommutativeRing c ℓ)
  (nontrivial : ¬ (CommutativeRing._≈_ R (CommutativeRing.1# R) (CommutativeRing.0# R))) where

open import Algebra.StrassenPreorder using (IsStrassenPreorder)
open import Arithmetic.TensorRestrictionSemiring (CommutativeRing.commutativeSemiring R) 3
  using (tensorSemiring; PTensor; tensor; _≳_; 𝟘)
open import Arithmetic.TensorStrassenNat (CommutativeRing.commutativeSemiring R) as Nat
open import Arithmetic.TensorStrassenReflect R nontrivial using (reflect)

tensorStrassenPreorder : IsStrassenPreorder tensorSemiring Nat._≲_
tensorStrassenPreorder = record
  { isPreorder       = Nat.≲-isPreorder
  ; natCast-reflects = λ {n} {m} p →
      reflect (Nat.≲-resp (Nat.natT≃PT n) (Nat.natT≃PT m) p)
  ; natCast-monotone = Nat.natCast-mono
  ; add-mono         = Nat.add-mono
  ; mul-mono         = Nat.mul-mono
  ; bounded          = Nat.bounded
  }

-- Zero is least.
zero-least : ∀ X → 𝟘 Nat.≲ X
zero-least = Nat.least
