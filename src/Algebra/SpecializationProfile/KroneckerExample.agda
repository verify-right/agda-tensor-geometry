{-# OPTIONS --safe --without-K #-}
-- A = diag(1, t), B = diag(1, t²) over 𝔽₂[t]: the orders of A ⊗ B are the pairwise sums of (0, 1) and (0, 2), sorted
-- (0, 1, 2, 3); checked on the Smith form computed by the generic algorithm. A zero factor gives rank 0.
module Algebra.SpecializationProfile.KroneckerExample where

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
open import Algebra.Bundles using (CommutativeRing)
open import Matrix.Kronecker (CommutativeRing.commutativeSemiring polyRing) using (_⊗_)
open import Matrix.Base (CommutativeRing.semiring polyRing) using (Matrix)

t⁰ t¹ t² : Poly
t⁰ = i ∷ []
t¹ = o ∷ i ∷ []
t² = o ∷ o ∷ i ∷ []

A B Z : Matrix 2 2
A zero zero = t⁰
A (suc _) (suc _) = t¹
A _ _ = []
B zero zero = t⁰
B (suc _) (suc _) = t²
B _ _ = []
Z _ _ = []

sigmas : List ℕ
sigmas = map (σ (normal (smith (A ⊗ B)))) (upTo 4)

pairwise-sums : sigmas ≡ 0 ∷ 1 ∷ 2 ∷ 3 ∷ []
pairwise-sums = refl

zero-factor : rk (normal (smith (Z ⊗ B))) ≡ 0
zero-factor = refl
