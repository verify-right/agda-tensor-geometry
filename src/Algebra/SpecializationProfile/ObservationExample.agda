{-# OPTIONS --safe --without-K #-}
-- A = diag(t²) and B = diag(1, t, t³) over 𝔽₂[t], presented by their diagonal orders (`diagonal-profile`'s
-- presentation `monomial-profile (diag-monomial d nz)`). At x = 2 in (ℕ, +, ·) the presentations have generating
-- sums 4 and 11, and `dsum-presented` gives genOrders (Smith form of A ⊕ B) = 4 + 11 = 15.
module Algebra.SpecializationProfile.ObservationExample where

open import Data.Nat.Base using (ℕ; _+_)
open import Data.Nat.Properties using (*-+-commutativeSemiring)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Fin.Properties using (_≟_)
open import Data.List.Base using (_∷_; [])
open import Relation.Binary.PropositionalEquality using (_≡_; refl; trans)
open import Relation.Nullary using (¬_)
open import Data.Empty using (⊥)
open import Freyd.F2 using (F; o; i; isField; inverse; nontrivial)
open import Algebra.Bundles using (CommutativeRing)
open import Algebra.Polynomial.Base isField using (Poly; polyRing; _≈ₚ_; at) renaming (coeff to coeffₚ)
open import Algebra.PolynomialEuclidean isField _≟_ inverse nontrivial using (smith)
open import Algebra.SpecializationProfile.Observation isField _≟_ inverse nontrivial *-+-commutativeSemiring 2
open import Algebra.SpecializationProfile.Generating isField _≟_ inverse nontrivial *-+-commutativeSemiring 2 using (genOrders)
open import Algebra.SpecializationProfile.Monomial isField _≟_ inverse nontrivial using (monomial-profile)
open import Algebra.SpecializationProfile.Diagonal isField _≟_ inverse nontrivial using (diag-monomial; orders)
open import Algebra.GeneratingSum *-+-commutativeSemiring using (gen)
open import Algebra.SmithShape polyRing using (Result)
open import Matrix.QuotientDiagonal polyRing using (diag)
open import Matrix.DirectSum polyRing using (dsum)

t⁰ t¹ t² t³ : Poly
t⁰ = i ∷ []
t¹ = o ∷ i ∷ []
t² = o ∷ o ∷ i ∷ []
t³ = o ∷ o ∷ o ∷ i ∷ []

dA : Fin 1 → Poly
dA _ = t²
dB : Fin 3 → Poly
dB zero = t⁰
dB (suc zero) = t¹
dB (suc (suc zero)) = t³

-- A nonzero coefficient at degree k separates a polynomial from 0 = [].
nz : ∀ {p : Poly} k → coeffₚ p k ≡ i → ¬ (p ≈ₚ [])
nz k h e = absurd (Eq.trans (Eq.sym h) (at e k))
  where
  import Relation.Binary.PropositionalEquality as Eq
  absurd : i ≡ o → ⊥
  absurd ()

nzA : ∀ a → ¬ (dA a ≈ₚ [])
nzA a = nz 2 refl

nzB : ∀ b → ¬ (dB b ≈ₚ [])
nzB zero = nz 0 refl
nzB (suc zero) = nz 1 refl
nzB (suc (suc zero)) = nz 3 refl

A : _
A = diag dA
B : _
B = diag dB

rA = smith A
rB = smith B
r  = smith (dsum A B)

-- For all Smith forms of A, B and A ⊕ B; `smith` is not evaluated.
presented-by : ∀ (rA : Result A) (rB : Result B) (r : Result (dsum A B)) →
  genOrders r ≡ gen 2 (orders dA nzA) + gen 2 (orders dB nzB)
presented-by rA rB r = dsum-presented rA rB r (monomial-profile (diag-monomial dA nzA) rA) (monomial-profile (diag-monomial dB nzB) rB)

presented : genOrders r ≡ gen 2 (orders dA nzA) + gen 2 (orders dB nzB)
presented = presented-by rA rB r

-- By `presented`, only the two sums of the presentations are evaluated.
value : genOrders r ≡ 15
value = trans presented refl
