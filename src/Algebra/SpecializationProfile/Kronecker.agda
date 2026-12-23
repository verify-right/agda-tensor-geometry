{-# OPTIONS --safe --without-K #-}
-- The specialization profile of a Kronecker product (RP-3b): the t-orders of A ⊗ B are the pairwise sums.
--
-- For Smith forms rA of A, rB of B and r of A ⊗ B (`kron-profile`):
--   R r = R rA · R rB (so A ⊗ B has rank 0 when A or B does), and the t-orders of r are the sorted list of
--   σ rA a + σ rB b over all pairs (a, b), a < R rA, b < R rB.
-- Proof. A ⊗ B is equivalent to DA ⊗ DB for the Smith forms DA, DB (`Matrix.KroneckerEquivalence.kron-equivalent`),
-- which is presented by scaled unit rows with scalars sₐ·sᵦ (`Algebra.MonomialKronecker`); the t-order of a product is
-- the sum of the orders (`valuation-mul`). Apply `Algebra.SpecializationProfile.Monomial.monomial-profile`.
-- The pivots sₐsᵦ need not form a divisibility chain, so the Smith form of A ⊗ B is not the pivot list of DA ⊗ DB; only
-- the t-orders are determined, by the sorted pairwise sums.
-- Reference: R. Horn and C. Johnson, Topics in Matrix Analysis, Cambridge Univ. Press 1991, §4.2 (the Kronecker product
-- of Smith forms); S. Lang, Algebra, rev. 3rd ed., Ch. XIII §4.
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
open import Relation.Binary.Definitions using (DecidableEquality)
module Algebra.SpecializationProfile.Kronecker {A : Set}
  {_⊕_ _⊗_ : A → A → A} {⊖_ : A → A} {𝟘 𝟙 : A}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (_≟_ : DecidableEquality A)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (1≢0 : 𝟙 ≢ 𝟘)
  where

open import Algebra.Bundles using (CommutativeRing)
open import Algebra.Polynomial.Base isField using (polyRing)
open import Algebra.SpecializationProfile isField _≟_ inverse 1≢0
open import Algebra.SpecializationProfile.Monomial isField _≟_ inverse 1≢0 using (Profile; monomial-profile; profile-cong)
open import Algebra.SpecializationProfile.SmithMonomial isField _≟_ inverse 1≢0 using (smith-monomial; smith-orders)
open import Algebra.SpecializationProfile.Compose isField _≟_ inverse 1≢0 using (transfer)
open import Algebra.MonomialMinors polyRing T using (Monomial; w)
open import Algebra.MonomialKronecker polyRing T using (kron-monomial; index)
open import Algebra.UniformizerValuation polyRing using (valuation; valuation-mul)
open import Matrix.Kronecker (CommutativeRing.commutativeSemiring polyRing) using () renaming (_⊗_ to _⊗ₘ_)
open import Matrix.KroneckerEquivalence polyRing using (kron-equivalent)
open import Matrix.Equivalence polyRing using (eq-sym)
import Algebra.SmithShape polyRing as S
open S using (Result)
open import Matrix.Base (CommutativeRing.semiring polyRing) using (Matrix)
open import Data.Nat.Base as ℕ using (ℕ)
open import Data.Fin.Base as Fin using (Fin; toℕ)
open import Data.Product.Base using (proj₁; proj₂)
import Relation.Binary.PropositionalEquality as P
open P using (_≡_)
open import Relation.Nullary using (¬_)
open CommutativeRing polyRing using (_≈_; 0#)

val-cong : ∀ {x y} → x ≡ y → (p : ¬ (x ≈ 0#)) (q : ¬ (y ≈ 0#)) → valuation T x p ≡ valuation T y q
val-cong P.refl p q = valuation-irrel _ p q

module _ {m n p q} {A : Matrix m n} {B : Matrix p q} (rA : Result A) (rB : Result B) (r : Result (A ⊗ₘ B)) where
  private
    nA = Result.normal rA
    nB = Result.normal rB
    MoA = smith-monomial nA
    MoB = smith-monomial nB
    Mo = kron-monomial MoA MoB
    e : _
    e = kron-equivalent (Result.equivalent rA) (Result.equivalent rB)
    r′ : Result (Result.D rA ⊗ₘ Result.D rB)
    r′ = transfer (eq-sym e) r

  -- The t-orders σ rA a + σ rB b over all pairs (a, b).
  pair-sums : Fin (R rA ℕ.* R rB) → ℕ
  pair-sums x = ord rA (toℕ (proj₁ (index MoA MoB x))) ℕ.+ ord rB (toℕ (proj₂ (index MoA MoB x)))

  pair-sums-orders : ∀ x → w Mo x ≡ pair-sums x
  pair-sums-orders x = P.trans
    (valuation-mul T (Monomial.s MoA a) (Monomial.s MoB b) (Monomial.s-nz MoA a) (Monomial.s-nz MoB b))
    (P.cong₂ ℕ._+_ (smith-orders nA a) (smith-orders nB b))
    where
    a = proj₁ (index MoA MoB x)
    b = proj₂ (index MoA MoB x)

  kron-profile : Profile r (R rA ℕ.* R rB) pair-sums
  kron-profile = record
    { rank-eq = Profile.rank-eq P′ ; S = Profile.S P′ ; δ-eq = Profile.δ-eq P′ ; σ-eq = Profile.σ-eq P′ }
    where
    P′ : Profile r′ (R rA ℕ.* R rB) pair-sums
    P′ = profile-cong pair-sums-orders (monomial-profile Mo r′)
