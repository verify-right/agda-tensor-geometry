{-# OPTIONS --safe --without-K #-}
-- Natural-number multiples of 1# in an ordered semiring.
--
-- `Reflect` : (m × 1#) ≤ (n × 1#) → m ≤ n.
-- `inj-from-reflect` : Reflect and antisymmetry of ≤ on ℕ give injectivity of
--   n ↦ n × 1# (the two inequalities come from reflexivity of ≤ on ≈).
-- `reflect-from-axioms` : Reflect follows from these axioms on the order:
--   ≤ is reflexive on ≈ and transitive, + is monotone and left-cancellative
--   for ≤ in its right argument, 0# ≤ 1# and ¬ 1# ≤ 0#.
-- Proof: induction on m and n, using 0# ≤ n × 1# (`zero-≤-×1`).
module Arithmetic.NatMultiplesOrder where

open import Level using (_⊔_)
open import Algebra.Bundles using (Semiring)
open import Data.Empty using (⊥-elim)
open import Data.Nat.Base using (ℕ; zero; suc; z≤n; s≤s; _≤_)
import Data.Nat.Properties as NP
open import Relation.Binary.PropositionalEquality using (_≡_)
open import Relation.Nullary using (¬_)

module _ {c ℓ o} (S : Semiring c ℓ) (_≤ᵥ_ : Semiring.Carrier S → Semiring.Carrier S → Set o) where
  open Semiring S using (Carrier; _≈_; _+_; 0#; 1#; sym; trans; +-identityʳ)
    renaming (refl to ≈refl)
  open import Algebra.Properties.Semiring.Mult S using (_×_)

  Reflect : Set o
  Reflect = ∀ {m n} → (m × 1#) ≤ᵥ (n × 1#) → m ≤ n

  inj-from-reflect :
    (reflexive : ∀ {a b} → a ≈ b → a ≤ᵥ b) → Reflect →
    ∀ {a b} → (a × 1#) ≈ (b × 1#) → a ≡ b
  inj-from-reflect reflexive reflect eq =
    NP.≤-antisym (reflect (reflexive eq)) (reflect (reflexive (sym eq)))

  record OrderAxioms : Set (c ⊔ ℓ ⊔ o) where
    field
      reflexive : ∀ {a b} → a ≈ b → a ≤ᵥ b
      ≤-trans : ∀ {a b c} → a ≤ᵥ b → b ≤ᵥ c → a ≤ᵥ c
      +-monoʳ : ∀ {x y z} → y ≤ᵥ z → (x + y) ≤ᵥ (x + z)
      +-cancelʳ : ∀ {x y z} → (x + y) ≤ᵥ (x + z) → y ≤ᵥ z
      0≤1 : 0# ≤ᵥ 1#
      ¬1≤0 : ¬ (1# ≤ᵥ 0#)

  module _ (A : OrderAxioms) where
    open OrderAxioms A

    -- 0 ≤ 1 + 0 and 1 + 0 ≈ 1.
    private
      1+0≈1 : (1# + 0#) ≈ 1#
      1+0≈1 = +-identityʳ 1#

    zero-≤-×1 : ∀ n → 0# ≤ᵥ (n × 1#)
    zero-≤-×1 zero = reflexive ≈refl
    zero-≤-×1 (suc n) =
      ≤-trans 0≤1 (≤-trans (reflexive (sym 1+0≈1)) (+-monoʳ (zero-≤-×1 n)))

    reflect-from-axioms : Reflect
    reflect-from-axioms {zero} {n} _ = z≤n
    reflect-from-axioms {suc m} {zero} h =
      ⊥-elim (¬1≤0 (≤-trans (≤-trans (reflexive (sym 1+0≈1)) (+-monoʳ (zero-≤-×1 m))) h))
    reflect-from-axioms {suc m} {suc n} h = s≤s (reflect-from-axioms (+-cancelʳ h))
