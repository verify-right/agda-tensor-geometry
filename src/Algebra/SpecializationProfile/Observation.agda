{-# OPTIONS --safe --without-K #-}
-- Presentations of specialization profiles against the canonical invariant (typed resource observations, TC-1).
--
-- Canonical invariants of a matrix M over K[t] are determined by its Smith form: the rank R, the orders σ j
-- and the generating sum `genOrders r = Σ_{j<R} x^{σ j}` (`Algebra.SpecializationProfile.Generating`).
-- A presentation `Profile r Rk w` is witness data: an unsorted list w of Rk orders whose sorting is the list of
-- the σ j. Different presentations of one matrix exist (any reordering of w is again one when it is a
-- `Sorting`), so the length and order of w are not invariants.
--   * `presentation-gen`: every presentation computes the canonical value, `genOrders r ≈ gen x w`;
--     two presentations of the same Smith form have equal generating sums (`presentations-agree`).
--   * `dsum-presented`, `kron-presented`: the canonical value of a direct sum (Kronecker product) is the sum
--     (product) of the values computed from any presentations of the factors.
-- Not provided: a presentation of A ⊕ B built from presentations wA, wB of the factors. The Smith form of A ⊕ B is
-- presented by the merged orders of the Smith forms (`direct-sum-profile`); to obtain a presentation from
-- arbitrary wA, wB one needs invariance of `Fin.SelectionSort.Sorting` under permutation of the weights:
--   for w′ = w ∘ π (π a bijection of Fin n) and sortings S of w and S′ of w′, e S j ≡ e S′ j for all j < n.
-- That lemma is not in the library.
open import Algebra.Bundles using (CommutativeSemiring)
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
open import Relation.Binary.Definitions using (DecidableEquality)
module Algebra.SpecializationProfile.Observation {A : Set}
  {_⊕_ _⊗_ : A → A → A} {⊖_ : A → A} {𝟘 𝟙 : A}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (_≟_ : DecidableEquality A)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (1≢0 : 𝟙 ≢ 𝟘)
  {c ℓ} (S : CommutativeSemiring c ℓ) (x : CommutativeSemiring.Carrier S)
  where

open import Algebra.Bundles using (CommutativeRing)
open import Algebra.Polynomial.Base isField using (polyRing)
open import Algebra.SpecializationProfile.Generating isField _≟_ inverse 1≢0 S x
open import Algebra.SpecializationProfile.Monomial isField _≟_ inverse 1≢0 using (Profile)
open import Algebra.GeneratingSum S using (gen)
import Algebra.SmithShape polyRing as SS
open SS using (Result)
open import Matrix.DirectSum polyRing using (dsum)
open import Matrix.Kronecker (CommutativeRing.commutativeSemiring polyRing) using () renaming (_⊗_ to _⊗ₘ_)
open import Matrix.Base (CommutativeRing.semiring polyRing) using (Matrix)
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open CommutativeSemiring S using (Carrier; _≈_; _+_; _*_; trans; sym; +-cong; *-cong)

-- Any presentation computes the canonical value.
presentation-gen : ∀ {m n Rk} {M : Matrix m n} {r : Result M} {w : Fin Rk → ℕ} → Profile r Rk w → genOrders r ≈ gen x w
presentation-gen = profile-gen

presentations-agree : ∀ {m n Rk Rk′} {M : Matrix m n} {r : Result M} {w : Fin Rk → ℕ} {w′ : Fin Rk′ → ℕ} →
  Profile r Rk w → Profile r Rk′ w′ → gen x w ≈ gen x w′
presentations-agree P P′ = trans (sym (profile-gen P)) (profile-gen P′)

module _ {m n p q} {A : Matrix m n} {B : Matrix p q} (rA : Result A) (rB : Result B) where

  dsum-presented : ∀ {RA RB} {wA : Fin RA → ℕ} {wB : Fin RB → ℕ} (r : Result (dsum A B)) →
    Profile rA RA wA → Profile rB RB wB → genOrders r ≈ gen x wA + gen x wB
  dsum-presented r PA PB = trans (direct-sum-gen rA rB r) (+-cong (profile-gen PA) (profile-gen PB))

  kron-presented : ∀ {RA RB} {wA : Fin RA → ℕ} {wB : Fin RB → ℕ} (r : Result (A ⊗ₘ B)) →
    Profile rA RA wA → Profile rB RB wB → genOrders r ≈ gen x wA * gen x wB
  kron-presented r PA PB = trans (kron-gen rA rB r) (*-cong (profile-gen PA) (profile-gen PB))
