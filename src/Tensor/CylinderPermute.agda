{-# OPTIONS --safe --without-K #-}
-- Permuting blocks of a sum of products of cylinders (uniform blocks X i = B).
--
-- `prodF-perm`: the product over Fin T is invariant under a permutation of the index (the multiplicative instance of the
-- standard-library `sum-permute` for commutative monoids).
-- `block-permute π`: if f is a sum of r products of cylinders, so is x ↦ f (x ∘ π), with the same number of terms.
-- The new factor of block j is the old factor of block π⁻¹ j, applied to the same coordinates.
-- Blocks of different types would need a transport along π; only uniform blocks are treated.
open import Algebra.Bundles using (CommutativeRing)
module Tensor.CylinderPermute {c ℓ} (R : CommutativeRing c ℓ) where

open CommutativeRing R hiding (zero)
import Data.Nat.Base as ℕ
open ℕ using (ℕ)
import Data.Fin.Base as Fin
open Fin using (Fin)
open import Data.Fin.Permutation as Perm using (Permutation′; _⟨$⟩ˡ_; _⟨$⟩ʳ_)
open import Data.List.Base using (List; []; _∷_; map; length)
open import Function.Base using (_∘_)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
import Relation.Binary.PropositionalEquality as ≡
import Data.List.Properties as LP
import Algebra.Properties.CommutativeMonoid.Sum as Sum
open import Tensor.Cylinder R

-- prodF is the sum of the multiplicative commutative monoid.
open Sum *-commutativeMonoid using (sum; sum-permute)

prodF-sum : ∀ {n} (a : Fin n → Carrier) → prodF a ≈ sum a
prodF-sum {ℕ.zero} a = refl
prodF-sum {ℕ.suc n} a = *-cong refl (prodF-sum (λ i → a (Fin.suc i)))

prodF-perm : ∀ {T} (π : Permutation′ T) (a : Fin T → Carrier) → prodF a ≈ prodF (a ∘ (π ⟨$⟩ʳ_))
prodF-perm π a = trans (prodF-sum a) (trans (sum-permute a π) (sym (prodF-sum (a ∘ (π ⟨$⟩ʳ_)))))

module _ {T : ℕ} {B : Set} (π : Permutation′ T) where

  private
    U : Fin T → Set
    U _ = B
    σ τ : Fin T → Fin T
    σ = π ⟨$⟩ʳ_
    τ = π ⟨$⟩ˡ_

  permPt : Pt U → Pt U
  permPt x = x ∘ σ

  permTerm : Term U → Term U
  permTerm t j rest = t (τ j) (λ k p → rest (σ k) (λ e → p (≡.trans (≡.sym (Perm.inverseˡ π)) (≡.cong τ e))))

  evalTerm-permute : ∀ t x → evalTerm U (permTerm t) x ≈ evalTerm U t (permPt x)
  evalTerm-permute t x = sym (prodF-perm (Perm.flip π) (λ i → t i (restrict U i (permPt x))))

  evalSum-permute : ∀ ts x → evalSum U (map permTerm ts) x ≈ evalSum U ts (permPt x)
  evalSum-permute [] x = refl
  evalSum-permute (t ∷ ts) x = +-cong (evalTerm-permute t x) (evalSum-permute ts x)

  block-permute : ∀ {f} → Cyl U f → Cyl U (λ x → f (permPt x))
  block-permute (cyl ts s) = cyl (map permTerm ts) (λ x → trans (s (permPt x)) (sym (evalSum-permute ts x)))

  length-block-permute : ∀ {f} (k : Cyl U f) → length (terms (block-permute k)) ≡ length (terms k)
  length-block-permute k = LP.length-map permTerm (terms k)
