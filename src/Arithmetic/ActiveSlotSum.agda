{-# OPTIONS --safe --without-K #-}
-- An injection e : Fin r → Fin n selects r active slots out of n. If f
-- vanishes outside the image of e, the full sum over Fin n equals the
-- selected sum over Fin r, reindexed along e.
--
-- Assumption. e is injective: e i ≡ e j implies i ≡ j.
--
-- This generalizes Arithmetic.SelectionScatter.sum-single (the case r = 1,
-- e the constant function at the one nonzero index) to an injective family
-- of r summands. Not a port of a formal source; an elementary finite-sum
-- reindexing fact, the semiring analogue of summing over a finite subset.
open import Algebra.Bundles using (CommutativeSemiring)
module Arithmetic.ActiveSlotSum {c ℓ} (R : CommutativeSemiring c ℓ) where

open CommutativeSemiring R hiding (zero)
open import Data.Empty using (⊥-elim)
open import Data.Nat.Base as ℕ using ()
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Fin.Properties using (_≟_; suc-injective)
open import Relation.Nullary using (Dec; yes; no)
open import Relation.Binary.PropositionalEquality as P using (_≡_; _≢_)
open import Matrix.Base semiring using (sum; sum-cong-≋; sum-zero)

-- f with its value at t replaced by 0#.
zero-at : ∀ {n} → Fin n → (Fin n → Carrier) → Fin n → Carrier
zero-at t f j with j ≟ t
... | yes _ = 0#
... | no  _ = f j

zero-at-eq : ∀ {n} (t : Fin n) (f : Fin n → Carrier) → zero-at t f t ≈ 0#
zero-at-eq t f with t ≟ t
... | yes _  = refl
... | no  ne = ⊥-elim (ne P.refl)

zero-at-neq : ∀ {n} (t : Fin n) (f : Fin n → Carrier) {j} → j ≢ t → zero-at t f j ≈ f j
zero-at-neq t f {j} ne with j ≟ t
... | yes eq = ⊥-elim (ne eq)
... | no  _  = refl

-- Removing one summand: the sum is that summand plus the sum with it zeroed.
sum-remove : ∀ {n} (t : Fin n) (f : Fin n → Carrier) → sum f ≈ f t + sum (zero-at t f)
sum-remove {ℕ.suc n} zero f =
  +-cong refl
    (sym (trans (+-cong (zero-at-eq zero f)
                         (sum-cong-≋ {n} (λ i → zero-at-neq zero f (λ ()))))
                 (+-identityˡ _)))
sum-remove {ℕ.suc n} (suc t) f =
  trans (+-cong refl (sum-remove t (λ i → f (suc i))))
  (trans (sym (+-assoc _ _ _))
  (trans (+-cong (+-comm _ _) refl)
  (trans (+-assoc _ _ _)
         (+-cong refl (sym step)))))
  where
  zero-match : ∀ i → zero-at (suc t) f (suc i) ≈ zero-at t (λ k → f (suc k)) i
  zero-match i with suc i ≟ suc t
  ... | yes eq = sym (P.subst (λ x → zero-at t (λ k → f (suc k)) x ≈ 0#)
                               (P.sym (suc-injective eq)) (zero-at-eq t (λ k → f (suc k))))
  ... | no  ne = sym (zero-at-neq t (λ k → f (suc k)) (λ eq → ne (P.cong suc eq)))

  step : sum (zero-at (suc t) f) ≈ f zero + sum (zero-at t (λ k → f (suc k)))
  step = +-cong (zero-at-neq (suc t) f (λ ())) (sum-cong-≋ {n} zero-match)

-- The injective family of summands: the full sum selected along e.
active-slot-sum :
  ∀ {r n} (e : Fin r → Fin n) → (∀ {i j} → e i ≡ e j → i ≡ j) →
  (f : Fin n → Carrier) → (∀ j → (∀ i → j ≢ e i) → f j ≈ 0#) →
  sum f ≈ sum (λ i → f (e i))
active-slot-sum {ℕ.zero} {n} e einj f z = trans (sum-cong-≋ {n} (λ j → z j (λ ()))) (sum-zero n)
active-slot-sum {ℕ.suc r} {n} e einj f z =
  trans (sum-remove (e zero) f) (+-cong refl (trans ih (sum-cong-≋ {r} gcorr)))
  where
  e′ : Fin r → Fin n
  e′ i = e (suc i)

  e′-inj : ∀ {i j} → e′ i ≡ e′ j → i ≡ j
  e′-inj eq = suc-injective (einj eq)

  g : Fin n → Carrier
  g = zero-at (e zero) f

  e′-ne : ∀ i → e′ i ≢ e zero
  e′-ne i eq with einj eq
  ... | ()

  z′ : ∀ j → (∀ i → j ≢ e′ i) → g j ≈ 0#
  z′ j hyp with j ≟ e zero
  ... | yes eq = refl
  ... | no  ne = z j (λ { zero → ne ; (suc i) → hyp i })

  ih : sum g ≈ sum (λ i → g (e′ i))
  ih = active-slot-sum e′ e′-inj g z′

  gcorr : ∀ i → g (e′ i) ≈ f (e′ i)
  gcorr i = zero-at-neq (e zero) f (e′-ne i)
