{-# OPTIONS --safe --without-K #-}
-- A = diag(t²) and B = diag(1, t, t³) over 𝔽₂[t] have orders (2) and (0, 1, 3). The Smith form computed for dsum A B has
-- orders (0, 1, 2, 3), the sorted merge predicted by `direct-sum-profile`, and rank 4 = 1 + 3.
module Algebra.SpecializationProfile.DirectSumExample where

open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Fin.Properties using (_≟_)
open import Data.List.Base using (List; []; _∷_; map; upTo)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Freyd.F2 using (F; o; i; isField; inverse; nontrivial)
open import Algebra.Polynomial.Base isField using (Poly; polyRing)
open import Algebra.PolynomialEuclidean isField _≟_ inverse nontrivial using (smith)
open import Algebra.SpecializationProfile isField _≟_ inverse nontrivial
open import Algebra.SmithShape polyRing using (Result; normal)
open import Matrix.DirectSum polyRing using (dsum)
open import Algebra.Bundles using (CommutativeRing)
open import Matrix.Base (CommutativeRing.semiring polyRing) using (Matrix)

t⁰ t¹ t² t³ : Poly
t⁰ = i ∷ []
t¹ = o ∷ i ∷ []
t² = o ∷ o ∷ i ∷ []
t³ = o ∷ o ∷ o ∷ i ∷ []

A : Matrix 1 1
A _ _ = t²

B : Matrix 3 3
B zero zero = t⁰
B (suc zero) (suc zero) = t¹
B (suc (suc zero)) (suc (suc zero)) = t³
B _ _ = []

sigmas : List ℕ
sigmas = map (σ (normal (smith (dsum A B)))) (upTo 4)

merged-orders : sigmas ≡ 0 ∷ 1 ∷ 2 ∷ 3 ∷ []
merged-orders = refl

rank-four : rk (normal (smith (dsum A B))) ≡ 4
rank-four = refl
