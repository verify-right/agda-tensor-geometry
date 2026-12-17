{-# OPTIONS --safe --without-K #-}
-- Determinants of products through a narrower inner dimension vanish.
--
-- Over any commutative ring, if X : d × k and Y : k × d with k < d then det (X · Y) = 0 (`det-product-vanishes`).
-- Proof: Cauchy–Binet (`Matrix.CauchyBinet.cauchy-binet`) writes det (X · Y) as a sum over increasing words of length d
-- in Fin k, and there are none since an increasing word of length d needs d ≤ k.
open import Algebra.Bundles using (CommutativeRing)
module Tensor.RectangularDeterminant {c ℓ} (R : CommutativeRing c ℓ) where

open CommutativeRing R
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; z≤n; s≤s)
import Data.Nat.Properties as NP
open import Data.Fin.Base using (Fin; toℕ)
open import Data.Fin.Properties using (toℕ<n)
open import Data.Vec.Base using (Vec; []; _∷_; tabulate)
open import Data.Vec.Properties using (tabulate-∘)
open import Data.Product.Base using (_,_)
open import Data.Bool.Base using (if_then_else_)
open import Data.Empty using (⊥-elim)
open import Relation.Nullary using (Dec; yes; no; does)
import Relation.Binary.PropositionalEquality as P
open import Matrix.Base semiring using (Matrix; _·_)
open import Matrix.Determinant R using (det; D; box; box-cong; box-scale; rows-times)
open import Matrix.Determinant.Sign R using (Increasing; increasing?)
open import Matrix.CauchyBinet R using (cauchy-binet; increasing-weight)
open import Algebra.Properties.CommutativeMonoid.Sum +-commutativeMonoid using (sum)

private
  bound : ∀ {m d} ℓ′ (v : Vec (Fin m) d) → Increasing ℓ′ v → ℓ′ ℕ.≤ m → ℓ′ ℕ.+ d ℕ.≤ m
  bound {m} ℓ′ [] _ ℓ≤m = P.subst (ℕ._≤ m) (P.sym (NP.+-identityʳ ℓ′)) ℓ≤m
  bound {m} {suc d} ℓ′ (a ∷ v) (ℓ≤a , inc) _ = P.subst (ℕ._≤ m) (P.sym (NP.+-suc ℓ′ d))
    (NP.≤-trans (s≤s (NP.+-monoˡ-≤ d ℓ≤a)) (bound (suc (toℕ a)) v inc (toℕ<n a)))

  weight-zero : ∀ {k d} → k ℕ.< d → (S : Vec (Fin k) d) → (dd : Dec (Increasing 0 S)) → ∀ x →
    (if does dd then 1# else 0#) * x ≈ 0#
  weight-zero lt S (yes inc) x = ⊥-elim (NP.<⇒≱ lt (bound 0 S inc z≤n))
  weight-zero lt S (no _) x = zeroˡ x

det-product-vanishes : ∀ {d k} (X : Matrix d k) (Y : Matrix k d) → k ℕ.< d → det (X · Y) ≈ 0#
det-product-vanishes {d} {k} X Y lt =
  trans (reflexive (P.cong D (tabulate-∘ (λ r j → sum (λ l → r l * Y l j)) X)))
  (trans (cauchy-binet (tabulate X) Y)
  (trans (box-cong {d = d} (λ S → weight-zero lt S (increasing? 0 S) _))
  (trans (sym (box-cong {d = d} (λ v → zeroˡ 0#))) (trans (box-scale {d = d} 0# (λ _ → 0#)) (zeroˡ _)))))
