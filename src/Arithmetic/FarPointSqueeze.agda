{-# OPTIONS --safe --without-K #-}
-- A nonnegative excess bounded by one constant at every positive multiple is zero.
--
-- Eto, The Integers We Thought We Knew, the far-point step of A.6–A.10:
-- https://hexagonmath.org/pdf/2612.04265v1#page=45
--
-- LinearOverhead.Archimedean is the comparison
--   (suc i × a) ≤ (suc i × b) ∙ d for every i  ⇒  a ≤ b.
-- Instantiating b with the monoid identity ε and d with the constant K
-- gives (suc i × e) ≤ K ⇒ e ≤ ε, once n × ε ≈ ε. Nonnegativity ε ≤ e and
-- antisymmetry then give e ≈ ε. A bound that starts only past a threshold
-- T extends to every positive index because extra nonnegative copies only
-- increase the multiple.
--
-- This is one use of Archimedean. It is not a second proof of the comparison,
-- and it is not the wire-charge decomposition of SquareFixedLoss.
open import Algebra.Bundles using (CommutativeMonoid)
module Arithmetic.FarPointSqueeze {c e o} (commutativeMonoid : CommutativeMonoid c e)
  (let open CommutativeMonoid commutativeMonoid)
  (_≤_ : Carrier → Carrier → Set o)
  (≤-reflexive : ∀ {x y} → x ≈ y → x ≤ y)
  (≤-trans : ∀ {x y z} → x ≤ y → y ≤ z → x ≤ z)
  (∙-mono : ∀ {x y u v} → x ≤ y → u ≤ v → (x ∙ u) ≤ (y ∙ v))
  (≤-respʳ : ∀ {x y z} → y ≈ z → x ≤ y → x ≤ z)
  (antisym : ∀ {x y} → x ≤ y → y ≤ x → x ≈ y) where

open import Algebra.Properties.CommutativeMonoid.Mult commutativeMonoid
  using (_×_; ×-homo-+)
open import Data.Nat.Base using (ℕ; zero; suc)
import Data.Nat.Base as N
import Data.Nat.Properties as NP
open import Arithmetic.LinearOverhead commutativeMonoid _≤_ ≤-reflexive ≤-trans ∙-mono
  using (Archimedean)

private
  copies-ε : ∀ n → n × ε ≈ ε
  copies-ε zero    = refl
  copies-ε (suc n) = trans (identityˡ (n × ε)) (copies-ε n)

  copies-mono : ∀ {x : Carrier} → ε ≤ x → ∀ m n → (m × x) ≤ ((m N.+ n) × x)
  copies-mono {x} ε≤x m n = ≤-trans
    (≤-reflexive (sym (identityʳ (m × x))))
    (≤-trans (∙-mono (≤-reflexive refl) (copies-pos n))
      (≤-respʳ (sym (×-homo-+ x m n)) (≤-reflexive refl)))
    where
    copies-pos : ∀ k → ε ≤ (k × x)
    copies-pos zero    = ≤-reflexive refl
    copies-pos (suc k) = ≤-trans
      (≤-reflexive (sym (identityˡ ε)))
      (∙-mono ε≤x (copies-pos k))

-- m · e ≤ K for every positive m.
squeeze : Archimedean → ∀ e K → ε ≤ e →
  (∀ i → (suc i × e) ≤ K) → e ≈ ε
squeeze arch e K ε≤e bound = antisym
  (arch e ε K (λ i → ≤-respʳ
    (sym (trans (∙-cong (copies-ε (suc i)) refl) (identityˡ K)))
    (bound i)))
  ε≤e

-- The same bound from an arbitrary threshold onward.
squeeze-past : Archimedean → ∀ e K T → ε ≤ e →
  (∀ k → T N.≤ k → (k × e) ≤ K) → e ≈ ε
squeeze-past arch e K T ε≤e bound = squeeze arch e K ε≤e (λ i →
  ≤-trans (copies-mono ε≤e (suc i) T) (bound (suc i N.+ T) (NP.m≤n+m T (suc i))))
