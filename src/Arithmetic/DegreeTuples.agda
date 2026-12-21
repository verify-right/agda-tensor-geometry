{-# OPTIONS --safe --without-K #-}
-- Digits of a degree label.
--
-- A label in Fin ((cap + 1) ^ (r + 1)) is a head digit in Fin (cap + 1)
-- and a label of the remaining r digits. The standard-library bijection
-- combine / remQuot supplies the two directions. Summation along it is
-- Matrix.Kronecker.sum-combine. That module is parameterised by a
-- commutative semiring; the split itself uses only the additive monoid
-- of a finite sum.
open import Algebra.Bundles using (CommutativeSemiring)
module Arithmetic.DegreeTuples {c ℓ} (R : CommutativeSemiring c ℓ) where

open CommutativeSemiring R
open import Data.Nat.Base as ℕ using (ℕ; _^_)
open import Data.Fin.Base using (Fin; combine; remQuot)
open import Data.Fin.Properties using (combine-remQuot; remQuot-combine)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality using (_≡_)
open import Matrix.Base semiring using (sum)
open import Matrix.Kronecker R using (sum-combine)

-- Head digit and the remaining r digits.
split : ∀ cap r → Fin (ℕ.suc cap ℕ.^ ℕ.suc r) → Fin (ℕ.suc cap) × Fin (ℕ.suc cap ℕ.^ r)
split cap r i = remQuot {ℕ.suc cap} (ℕ.suc cap ℕ.^ r) i

join : ∀ cap r → Fin (ℕ.suc cap) → Fin (ℕ.suc cap ℕ.^ r) → Fin (ℕ.suc cap ℕ.^ ℕ.suc r)
join cap r = combine

join-split : ∀ cap r (i : Fin (ℕ.suc cap ℕ.^ ℕ.suc r)) →
  combine (proj₁ (split cap r i)) (proj₂ (split cap r i)) ≡ i
join-split cap r i = combine-remQuot {ℕ.suc cap} (ℕ.suc cap ℕ.^ r) i

split-join : ∀ cap r (h : Fin (ℕ.suc cap)) (t : Fin (ℕ.suc cap ℕ.^ r)) →
  split cap r (combine h t) ≡ (h , t)
split-join cap r h t = remQuot-combine {ℕ.suc cap} {ℕ.suc cap ℕ.^ r} h t

-- Reindex a sum along the digit split.
reindex : ∀ cap r (f : Fin (ℕ.suc cap ℕ.^ ℕ.suc r) → Carrier) →
  sum f ≈ sum {ℕ.suc cap} (λ h → sum {ℕ.suc cap ℕ.^ r} (λ t → f (combine h t)))
reindex cap r f = sum-combine (ℕ.suc cap) {ℕ.suc cap ℕ.^ r} f
