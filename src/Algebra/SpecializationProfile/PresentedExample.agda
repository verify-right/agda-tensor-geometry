{-# OPTIONS --safe --without-K #-}
-- The presentation of B = diag(1, t, t³) with its orders listed in reverse (3, 1, 0) still presents A ⊕ B and A ⊗ B
-- for A = diag(t²): `dsum-compose` and `kron-compose` build presentations of the composites from the factors'.
module Algebra.SpecializationProfile.PresentedExample where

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
open import Algebra.SpecializationProfile.Presented isField _≟_ inverse nontrivial
open import Algebra.SpecializationProfile.Observation isField _≟_ inverse nontrivial *-+-commutativeSemiring 2 using (presentation-gen)
open import Algebra.SpecializationProfile.Generating isField _≟_ inverse nontrivial *-+-commutativeSemiring 2 using (genOrders)
open import Algebra.SpecializationProfile.Monomial isField _≟_ inverse nontrivial using (monomial-profile; profile-cong)
open import Matrix.Kronecker (CommutativeRing.commutativeSemiring polyRing) using () renaming (_⊗_ to _⊗ₘ_)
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


-- B's orders reversed: Fin 3 → Fin 3, i ↦ 2 − i.
rev : Fin 3 → Fin 3
rev zero = suc (suc zero)
rev (suc zero) = suc zero
rev (suc (suc zero)) = zero

-- For all Smith forms rA, rB, r, rK of A, B, A ⊕ B and A ⊗ B; `smith` is not evaluated.
module Compose (rA : Result A) (rB : Result B) (r : Result (dsum A B)) (rK : Result (A ⊗ₘ B)) where

  PA = monomial-profile (diag-monomial dA nzA) rA
  PB′ = profile-reindex {w = λ i → orders dB nzB (rev i)} rev rev (λ { zero → refl ; (suc zero) → refl ; (suc (suc zero)) → refl })
    (λ { zero → refl ; (suc zero) → refl ; (suc (suc zero)) → refl })
    (profile-cong (λ { zero → refl ; (suc zero) → refl ; (suc (suc zero)) → refl }) (monomial-profile (diag-monomial dB nzB) rB))

  PA⊕B : _
  PA⊕B = dsum-compose rA rB r PA PB′

  -- The canonical value 2² + 2³ + 2¹ + 2⁰ = 15, from the presentation of A ⊕ B.
  value : genOrders r ≡ 15
  value = trans (presentation-gen PA⊕B) refl

  PA⊗B : _
  PA⊗B = kron-compose rA rB rK PA PB′

rK = smith (A ⊗ₘ B)

open Compose rA rB r rK public
