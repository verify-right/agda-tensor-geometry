{-# OPTIONS --safe --without-K #-}
-- Jet dimension formula Σ (L ∸ σ i) over 𝔽₂[t], for L = 1 … 4 (`Algebra.JetImage`).
--   diag(1, t²):  σ = (0, 2)   dimensions 1, 2, 4, 6
--   diag(t, t³):  σ = (1, 3)   dimensions 0, 1, 2, 4
--   zero matrix:  no pivots    dimensions 0, 0, 0, 0
--   2 × 3 matrix with a zero row (t, 0, t²; 0, 0, 0):  σ = (1)   dimensions 0, 1, 2, 3
-- At L = 1 the dimension is the rank of A(0).
module Algebra.JetImageExample where

open import Data.Nat.Base using (ℕ)
open import Data.Fin.Properties using (_≟_)
open import Data.List.Base using (List; []; _∷_; map)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Freyd.F2 using (isField; inverse; nontrivial)
open import Algebra.Bundles using (CommutativeRing)
open import Algebra.PolynomialEuclidean isField _≟_ inverse nontrivial using (smith)
open import Algebra.JetImage isField _≟_ inverse nontrivial using (jetDim)
open import Algebra.SpecializationProfile.Evaluation isField _≟_ inverse nontrivial using (z0)
open import Algebra.SpecializationProfileExample using (diag12; diag13; zeroRow; zeroM)
open import Algebra.Polynomial.Base isField using (polyRing)
open import Algebra.SmithShape polyRing using (normal; Smith)
open import Matrix.Base (CommutativeRing.semiring polyRing) using (Matrix)

dims : ∀ {m n} {B : Matrix m n} → Smith B → List ℕ
dims P = map (jetDim P) (1 ∷ 2 ∷ 3 ∷ 4 ∷ [])

diag12-dims : dims (normal (smith diag12)) ≡ 1 ∷ 2 ∷ 4 ∷ 6 ∷ []
diag12-dims = refl

diag13-dims : dims (normal (smith diag13)) ≡ 0 ∷ 1 ∷ 2 ∷ 4 ∷ []
diag13-dims = refl

zero-dims : dims (normal (smith zeroM)) ≡ 0 ∷ 0 ∷ 0 ∷ 0 ∷ []
zero-dims = refl

zeroRow-dims : dims (normal (smith zeroRow)) ≡ 0 ∷ 1 ∷ 2 ∷ 3 ∷ []
zeroRow-dims = refl

-- L = 1 gives the rank of A(0).
rank-one : jetDim (normal (smith diag12)) 1 ≡ z0 (normal (smith diag12))
rank-one = refl
