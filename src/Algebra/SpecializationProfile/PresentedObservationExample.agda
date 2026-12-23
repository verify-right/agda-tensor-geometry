{-# OPTIONS --safe --without-K #-}
-- diag(t²) is witnessed at grade 1 and diag(1, t, t³) at grade 3; the direct sum is witnessed at grade 1 + 3 and
-- the Kronecker product at grade 1 · 3 (`dsum-closed`, `kron-closed`).
module Algebra.SpecializationProfile.PresentedObservationExample where

open import Data.Nat.Base using (ℕ; _+_)
open import Data.Product.Base using (_,_)
open import Data.Nat.Properties using (*-+-commutativeSemiring; ≤-refl)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Fin.Properties using (_≟_)
open import Data.List.Base using (_∷_; [])
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Relation.Nullary using (¬_)
open import Data.Empty using (⊥)
open import Freyd.F2 using (F; o; i; isField; inverse; nontrivial)
open import Algebra.Bundles using (CommutativeRing)
open import Algebra.Polynomial.Base isField using (Poly; polyRing; _≈ₚ_; at) renaming (coeff to coeffₚ)
open import Algebra.PolynomialEuclidean isField _≟_ inverse nontrivial using (smith)
open import Algebra.SpecializationProfile.PresentedObservation isField _≟_ inverse nontrivial
open import Algebra.ResourceObservation using (Observation; Closed₂; ℕ-po)
open import Algebra.SpecializationProfile.Generating isField _≟_ inverse nontrivial *-+-commutativeSemiring 2 using (genOrders)
open import Algebra.SpecializationProfile.Monomial isField _≟_ inverse nontrivial using (monomial-profile; profile-cong)
open import Matrix.Kronecker (CommutativeRing.commutativeSemiring polyRing) using () renaming (_⊗_ to _⊗ₘ_)
open import Algebra.SpecializationProfile.Diagonal isField _≟_ inverse nontrivial using (diag-monomial; orders)
open import Algebra.GeneratingSum *-+-commutativeSemiring using (gen)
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

PA = monomial-profile (diag-monomial dA nzA) rA
PB = monomial-profile (diag-monomial dB nzB) rB

O = profile-observation smith

wA : Observation.W O (1 , 1 , A) 1
wA = 1 , orders dA nzA , ≤-refl , PA
wB : Observation.W O (3 , 3 , B) 3
wB = 3 , orders dB nzB , ≤-refl , PB

-- Grade 1 + 3 for A ⊕ B and 1 · 3 for A ⊗ B.
wA⊕B : Observation.W O ((1 , 1 , A) ⊞ (3 , 3 , B)) 4
wA⊕B = Closed₂.compose (dsum-closed smith) {1 , 1 , A} {3 , 3 , B} {1} {3} wA wB

wA⊗B : Observation.W O ((1 , 1 , A) ⊠ (3 , 3 , B)) 3
wA⊗B = Closed₂.compose (kron-closed smith) {1 , 1 , A} {3 , 3 , B} {1} {3} wA wB
