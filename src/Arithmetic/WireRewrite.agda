{-# OPTIONS --safe --without-K #-}
-- Exact local rewrite certificates for finite tensor networks over a commutative semiring.
-- A certificate states  lhs x ≈ Σ_a term a x  for all assignments x of the exposed ports.  The first checked law is
-- substitution into a client: contracting both sides with arbitrary factors F (over any finite set of summed indices)
-- preserves the identity, so a base identity is verified once and reused at every site.  Existence of base identities
-- (Euclidean tensor geometry, Thm 12.1 of the cited preprint) is NOT assumed here; only checked identities are composed.
open import Algebra.Bundles using (CommutativeSemiring)
module Arithmetic.WireRewrite {c ℓ} (R : CommutativeSemiring c ℓ) where

open CommutativeSemiring R using (Carrier; _≈_; _*_; semiring; refl; trans; sym; *-cong)
open import Matrix.Base semiring using (sum; sum-cong-≋; ∑-comm; *-distribˡ-sum)
open import Data.Nat.Base using (ℕ)
import Level
open import Data.Fin.Base using (Fin)

-- A rewrite of a function on the exposed assignments `X` into a finite sum of `n` branches.
record Rewrite (X : Set) (n : ℕ) : Set (c Level.⊔ ℓ) where
  field
    lhs  : X → Carrier
    term : Fin n → X → Carrier
    sound : ∀ x → lhs x ≈ sum {n} (λ a → term a x)

-- Substitution: contract with a client factor F over p summed assignments σ i.
substitute : ∀ {X n} (rw : Rewrite X n) p (F : Fin p → Carrier) (σ : Fin p → X) →
  sum {p} (λ i → F i * Rewrite.lhs rw (σ i)) ≈ sum {n} (λ a → sum {p} (λ i → F i * Rewrite.term rw a (σ i)))
substitute {n = n} rw p F σ = trans (sum-cong-≋ {p} (λ i → *-cong refl (Rewrite.sound rw (σ i))))
  (trans (sum-cong-≋ {p} (λ i → *-distribˡ-sum {n} (F i) _)) (∑-comm {p} {n} _))
