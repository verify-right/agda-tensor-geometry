{-# OPTIONS --safe --without-K #-}
-- Over ℕ, the injection Fin 2 → Fin 4 sending 0 ↦ 1 and 1 ↦ 3, with f
-- nonzero only at those two image entries: both sums equal 12. The empty
-- injection Fin 0 → Fin 3 with f everywhere zero gives both sums 0.
module Arithmetic.ActiveSlotSumExample where

open import Algebra.Bundles using (CommutativeSemiring)
open import Data.Nat.Base using (ℕ)
open import Data.Nat.Properties using (+-*-commutativeSemiring)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Empty using (⊥-elim)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl)
open import Matrix.Base (CommutativeSemiring.semiring +-*-commutativeSemiring) using (sum)
open import Arithmetic.ActiveSlotSum +-*-commutativeSemiring using (active-slot-sum)

e : Fin 2 → Fin 4
e zero       = suc zero
e (suc zero) = suc (suc (suc zero))

e-inj : ∀ {i j} → e i ≡ e j → i ≡ j
e-inj {zero}     {zero}     _  = refl
e-inj {zero}     {suc zero} ()
e-inj {suc zero} {zero}     ()
e-inj {suc zero} {suc zero} _  = refl

f : Fin 4 → ℕ
f zero                   = 0
f (suc zero)             = 5
f (suc (suc zero))       = 0
f (suc (suc (suc zero))) = 7

f-outside : ∀ j → (∀ i → j ≢ e i) → f j ≡ 0
f-outside zero                   _   = refl
f-outside (suc zero)             out = ⊥-elim (out zero refl)
f-outside (suc (suc zero))       _   = refl
f-outside (suc (suc (suc zero))) out = ⊥-elim (out (suc zero) refl)

sum-f : sum f ≡ 12
sum-f = refl

sum-selected : sum (λ i → f (e i)) ≡ 12
sum-selected = refl

active-slot-sum-example : sum f ≡ sum (λ i → f (e i))
active-slot-sum-example = active-slot-sum e e-inj f f-outside

e₀ : Fin 0 → Fin 3
e₀ ()

e₀-inj : ∀ {i j} → e₀ i ≡ e₀ j → i ≡ j
e₀-inj {()}

g : Fin 3 → ℕ
g _ = 0

g-outside : ∀ j → (∀ i → j ≢ e₀ i) → g j ≡ 0
g-outside _ _ = refl

sum-g : sum g ≡ 0
sum-g = refl

sum-g-selected : sum (λ i → g (e₀ i)) ≡ 0
sum-g-selected = refl

active-slot-sum-empty : sum g ≡ sum (λ i → g (e₀ i))
active-slot-sum-empty = active-slot-sum e₀ e₀-inj g g-outside
