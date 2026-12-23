{-# OPTIONS --safe --without-K #-}
-- Generating sums in (ℕ, +, ·) at x = 2 for the examples of `DirectSumExample` and `KroneckerExample`:
--   A = diag(t²), B = diag(1, t, t³):  P_A = 4, P_B = 1 + 2 + 8 = 11, P_{A⊕B} = 1 + 2 + 4 + 8 = 15 = P_A + P_B;
--   A = diag(1, t), B = diag(1, t²):   P_A = 3, P_B = 5, P_{A⊗B} = 15 = P_A · P_B.
module Algebra.SpecializationProfile.GeneratingExample where

open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Fin.Properties using (_≟_)
open import Data.List.Base using (List; []; _∷_)
open import Data.Nat.Properties using (*-+-commutativeSemiring)
open import Data.Product.Base using (_×_; _,_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Freyd.F2 using (F; o; i; isField; inverse; nontrivial)
open import Algebra.Bundles using (CommutativeRing)
open import Algebra.Polynomial.Base isField using (Poly; polyRing)
open import Algebra.PolynomialEuclidean isField _≟_ inverse nontrivial using (smith)
open import Algebra.SpecializationProfile.Generating isField _≟_ inverse nontrivial *-+-commutativeSemiring 2
open import Algebra.SmithShape polyRing using (Result)
open import Matrix.DirectSum polyRing using (dsum)
open import Matrix.Kronecker (CommutativeRing.commutativeSemiring polyRing) using (_⊗_)
open import Matrix.Base (CommutativeRing.semiring polyRing) using (Matrix)

t⁰ t¹ t² t³ : Poly
t⁰ = i ∷ []
t¹ = o ∷ i ∷ []
t² = o ∷ o ∷ i ∷ []
t³ = o ∷ o ∷ o ∷ i ∷ []

A₁ : Matrix 1 1
A₁ _ _ = t²

B₁ : Matrix 3 3
B₁ zero zero = t⁰
B₁ (suc zero) (suc zero) = t¹
B₁ (suc (suc zero)) (suc (suc zero)) = t³
B₁ _ _ = []

A₂ B₂ : Matrix 2 2
A₂ zero zero = t⁰
A₂ (suc _) (suc _) = t¹
A₂ _ _ = []
B₂ zero zero = t⁰
B₂ (suc _) (suc _) = t²
B₂ _ _ = []

direct-sum-values : (genOrders (smith A₁) ≡ 4) × (genOrders (smith B₁) ≡ 11) × (genOrders (smith (dsum A₁ B₁)) ≡ 15)
direct-sum-values = refl , refl , refl

kron-values : (genOrders (smith A₂) ≡ 3) × (genOrders (smith B₂) ≡ 5) × (genOrders (smith (A₂ ⊗ B₂)) ≡ 15)
kron-values = refl , refl , refl
