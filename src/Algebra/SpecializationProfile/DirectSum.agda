{-# OPTIONS --safe --without-K #-}
-- The specialization profile of a direct sum (RP-3a): the t-orders of A ⊕ B are the merge of the t-orders of A and B.
--
-- For Smith forms rA of A, rB of B and r of dsum A B:
--   `direct-sum-profile`: R r = R rA + R rB; the sums δ j of r are the sums of the j smallest elements of the combined
--   list (σ rA 0, …, σ rA (R rA − 1), σ rB 0, …, σ rB (R rB − 1)), and σ r j is the j-th smallest element.
-- Both lists are nondecreasing (`σ-mono`), so "j-th smallest element of the combined list" is the sorted merge.
-- Proof. A ⊕ B is equivalent to the direct sum of the Smith forms (`Matrix.DirectSum.dsum-equivalent`), which is
-- presented by scaled unit rows (`Algebra.MonomialDirectSum`, `Algebra.SpecializationProfile.SmithMonomial`); apply
-- `Algebra.SpecializationProfile.Monomial.monomial-profile` and `profile-invariance` of Smith forms of equivalent matrices.
-- Reference: S. Lang, Algebra, rev. 3rd ed., Ch. III §7 (invariant factors of a direct sum of modules); the orders are
-- the elementary divisors at the prime t.
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
open import Relation.Binary.Definitions using (DecidableEquality)
module Algebra.SpecializationProfile.DirectSum {A : Set}
  {_⊕_ _⊗_ : A → A → A} {⊖_ : A → A} {𝟘 𝟙 : A}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (_≟_ : DecidableEquality A)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (1≢0 : 𝟙 ≢ 𝟘)
  where

open import Algebra.Bundles using (CommutativeRing)
open import Algebra.Polynomial.Base isField using (polyRing)
open import Algebra.SpecializationProfile isField _≟_ inverse 1≢0 hiding (valuation-irrel)
open import Algebra.SpecializationProfile isField _≟_ inverse 1≢0 using (valuation-irrel)
open import Algebra.SpecializationProfile.Monomial isField _≟_ inverse 1≢0 using (Profile; monomial-profile; profile-cong)
open import Algebra.SpecializationProfile.SmithMonomial isField _≟_ inverse 1≢0 using (smith-monomial; smith-orders)
open import Algebra.SpecializationProfile.Compose isField _≟_ inverse 1≢0 using (transfer)
open import Algebra.MonomialMinors polyRing T using (Monomial; w)
open import Algebra.MonomialDirectSum polyRing T using (dsum-monomial; pair; pair-↑ˡ; pair-↑ʳ)
open import Algebra.UniformizerValuation polyRing using (valuation)
open import Matrix.DirectSum polyRing using (dsum; dsum-equivalent)
open import Matrix.Equivalence polyRing using (eq-sym)
open import Matrix.BlockCat (CommutativeRing.semiring polyRing) using (fin-cases)
import Algebra.SmithShape polyRing as S
open S using (Result)
open import Matrix.Base (CommutativeRing.semiring polyRing) using (Matrix)
open import Data.Nat.Base as ℕ using (ℕ; _≤_)
open import Data.Nat.Base using () renaming (_+_ to _+ℕ_)
open import Data.Fin.Base as Fin using (Fin; toℕ; _↑ˡ_; _↑ʳ_)
open import Relation.Nullary using (¬_)
import Relation.Binary.PropositionalEquality as P
open P using (_≡_)

open CommutativeRing polyRing using (_≈_; 0#)

val-cong : ∀ {x y} → x ≡ y → (p : ¬ (x ≈ 0#)) (q : ¬ (y ≈ 0#)) → valuation T x p ≡ valuation T y q
val-cong P.refl p q = valuation-irrel _ p q

module _ {m n p q} {A : Matrix m n} {B : Matrix p q} (rA : Result A) (rB : Result B) (r : Result (dsum A B)) where
  private
    nA = Result.normal rA
    nB = Result.normal rB
    MoA = smith-monomial nA
    MoB = smith-monomial nB
    Mo = dsum-monomial MoA MoB
    e : _
    e = dsum-equivalent (Result.equivalent rA) (Result.equivalent rB)
    r′ : Result (dsum (Result.D rA) (Result.D rB))
    r′ = transfer (eq-sym e) r

  ordA : Fin (R rA) → ℕ
  ordA a = ord rA (toℕ a)

  ordB : Fin (R rB) → ℕ
  ordB b = ord rB (toℕ b)

  -- The t-orders of the pivots, concatenated.
  merged : Fin (R rA +ℕ R rB) → ℕ
  merged = pair ordA ordB

  merged-orders : ∀ x → w Mo x ≡ merged x
  merged-orders = fin-cases (R rA) (R rB) _
    (λ a → P.trans (val-cong (pair-↑ˡ (Monomial.s MoA) (Monomial.s MoB) a) _ _) (P.trans (smith-orders nA a) (P.sym (pair-↑ˡ ordA ordB a))))
    (λ b → P.trans (val-cong (pair-↑ʳ (Monomial.s MoA) (Monomial.s MoB) b) _ _) (P.trans (smith-orders nB b) (P.sym (pair-↑ʳ ordA ordB b))))

  direct-sum-profile : Profile r (R rA +ℕ R rB) merged
  direct-sum-profile = record
    { rank-eq = Profile.rank-eq P′ ; S = Profile.S P′ ; δ-eq = Profile.δ-eq P′ ; σ-eq = Profile.σ-eq P′ }
    where
    P′ : Profile r′ (R rA +ℕ R rB) merged
    P′ = profile-cong merged-orders (monomial-profile Mo r′)
