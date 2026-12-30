{-# OPTIONS --safe --without-K #-}
-- A point or a concrete restriction of placed tensors. A diagonal
-- upper bound for the catalyst also gives constant asymptotic overhead.
open import Algebra.Bundles using (CommutativeRing)
open import Relation.Nullary using (¬_)
module Arithmetic.TensorPolynomialComparison {c ℓ} (R : CommutativeRing c ℓ)
    (nontrivial : ¬ CommutativeRing._≈_ R (CommutativeRing.1# R) (CommutativeRing.0# R)) where

private
  S = CommutativeRing.commutativeSemiring R
open import Arithmetic.TensorRestrictionSemiring S 3 using (PTensor; _≳_; _⊗_; 𝟙; tensorSemiring)
open import Arithmetic.TensorStrassenNat S using (natT)
open import Arithmetic.TensorStrassen R nontrivial using (tensorStrassenPreorder; zero-least)
open import Algebra.PolyCertSyntax using (ev; Poly)
open import Algebra.PolyCertComparison using (Rule; Test; compare; asymptotic)
open import Algebra.AsymptoticComparison using (AsymptoticLe)
open import Algebra.StrassenPreorder using (IsStrassenPreorder)
open import Data.Nat.Base using (ℕ; _≤_)
open import Data.List.Base using (List)
open import Data.List.Relation.Unary.All using (All)
open import Data.Vec.Base using (Vec; lookup)
open import Data.Product.Base using (Σ; _,_; _×_)
open import Data.Sum.Base using (_⊎_)
open import Level using (_⊔_)

private
  T = tensorSemiring
  P = tensorStrassenPreorder

module _ {n : ℕ} (X : Vec PTensor n) where
  private
    value : Poly n → PTensor
    value p = ev T p X

  Restriction : Rule n → Set (c ⊔ ℓ)
  Restriction (p , q) = value p ≳ value q

  module _ (N M : ℕ) (np : 1 ≤ N) (mp : 1 ≤ M)
    (lo : ∀ i → lookup X i ≳ 𝟙) (hi : ∀ i → natT M ≳ lookup X i)
    (rs : List (Rule n)) (rules : All Restriction rs)
    (U V : Poly n) (active : value U ≳ 𝟙) where

    restriction-or-point : Test N M rs U V ⊎
      (Σ PTensor λ k → (k ≳ 𝟙) × ((value U ⊗ k) ≳ (value V ⊗ k)))
    restriction-or-point = compare T P zero-least X N M np mp lo hi rs rules U V active

    asymptotic-restriction : ¬ Test N M rs U V →
      AsymptoticLe T (IsStrassenPreorder.isPreorder P) (IsStrassenPreorder.mul-mono P) (value V) (value U)
    asymptotic-restriction = asymptotic T P zero-least X N M np mp lo hi rs rules U V active
