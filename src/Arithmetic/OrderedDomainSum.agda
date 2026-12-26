{-# OPTIONS --safe --without-K #-}
-- Sums Σ_{n<M} f n in an ordered domain.
--
-- Congruence, additivity, the sum with one nonzero term and the removal of zero terms are the laws of
-- Algebra.BoundedSum for the additive monoid. Only the two order laws are proved here:
--   sum-nonneg   nonnegative terms have a nonnegative sum
--   term≤sum     a term is at most the sum, if all terms are nonnegative.
open import Arithmetic.OrderedDomain using (OrderedDomain; module Lemmas)

module Arithmetic.OrderedDomainSum (T : OrderedDomain) where

import Algebra.BoundedSum as Bounded
open import Algebra.Bundles using (CommutativeRing)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc)
import Data.Nat.Properties as NP
open import Data.Sum.Base using (inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (refl; sym; trans; subst)

open OrderedDomain T
open Lemmas T

sum : ℕ → (ℕ → Carrier) → Carrier
sum zero f = 0#
sum (suc M) f = sum M f + f M

open Bounded.CommutativeLaws (CommutativeRing.+-commutativeMonoid commutativeRing) {sum}
  record { at-zero = λ _ → refl ; at-suc = λ _ _ → refl } public
  using (closed) renaming (cong to sum-cong; ∙-homo to sum-+; vanishes to sum-zero; single to sum-single; extend to sum-extend)

sum-nonneg : ∀ M {f} → (∀ n → n ℕ.< M → 0# ≤ f n) → 0# ≤ sum M f
sum-nonneg = closed (0# ≤_) (λ e → subst (0# ≤_) (sym e)) ≤-refl
  (λ h h′ → subst (_≤ _) (+-identityʳ 0#) (+-mono-≤ h h′))

term≤sum : ∀ M {f} → (∀ n → n ℕ.< M → 0# ≤ f n) → ∀ i → i ℕ.< M → f i ≤ sum M f
term≤sum (suc M) {f} h i i<1+M with NP.m<1+n⇒m<n∨m≡n i<1+M
... | inj₁ i<M = subst (_≤ sum (suc M) f) (+-identityʳ _) (+-mono-≤ (term≤sum M (λ n n<M → h n (NP.m<n⇒m<1+n n<M)) i i<M) (h M (NP.n<1+n M)))
... | inj₂ refl = subst (_≤ sum (suc M) f) (+-identityˡ _) (+-mono-≤ (sum-nonneg M (λ n n<M → h n (NP.m<n⇒m<1+n n<M))) ≤-refl)
