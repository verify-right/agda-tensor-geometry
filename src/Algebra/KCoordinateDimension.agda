{-# OPTIONS --safe --without-K #-}
-- Invariance of dimension for K-coordinate systems on plain K-columns.
--
-- `Algebra.CoordinateSystem` (agda-linear-algebra) for V = Fin m → K: a `Sys rel ℓ` is a K-linear isomorphism from the
-- quotient of `Fin m → K` by `rel` onto K^ℓ, and two systems for the same `rel` have the same length
-- (`dimension-unique`).
-- Reference: S. Lang, Linear Algebra, 3rd ed., Springer, 1987, Ch. V §3, Theorem 3.1 and Corollary.
open import Algebra.Bundles using (CommutativeRing)
open import Data.Nat.Base using (ℕ)
open import Data.Product.Base using (∃)
open import Relation.Nullary using (¬_)
open import Relation.Nullary.Decidable using (Dec)
module Algebra.KCoordinateDimension {c ℓ} (K : CommutativeRing c ℓ)
  (zero? : ∀ a → Dec (CommutativeRing._≈_ K a (CommutativeRing.0# K)))
  (inv : ∀ a → ¬ (CommutativeRing._≈_ K a (CommutativeRing.0# K)) →
         ∃ λ b → CommutativeRing._≈_ K (CommutativeRing._*_ K a b) (CommutativeRing.1# K))
  (nz1 : ¬ (CommutativeRing._≈_ K (CommutativeRing.1# K) (CommutativeRing.0# K))) where

open import Data.Fin.Base using (Fin)
import Matrix.Base (CommutativeRing.semiring K) as KB
open import Algebra.FinSumSupport (CommutativeRing.+-monoid K) using (sum-zeros)
open import Algebra.Properties.CommutativeMonoid.Sum (CommutativeRing.+-commutativeMonoid K) using (sum; sum-cong-≋)
import Algebra.CoordinateSystem K zero? inv nz1 as CoordinateSystem
open CommutativeRing K using (Carrier; 0#; _+_; _*_; _≈_; +-identityˡ)

-- columns, their sum and scalar multiples
Col : ℕ → Set c
Col m = Fin m → Carrier

infix 4 _≋_
_≋_ : ∀ {m} → Col m → Col m → Set ℓ
v ≋ w = ∀ i → v i ≈ w i

_⊞_ : ∀ {m} → Col m → Col m → Col m
(v ⊞ w) i = v i + w i

_·_ : ∀ {m} → Carrier → Col m → Col m
(a · v) i = a * v i

O : ∀ {m} → Col m
O _ = 0#

sumᴷ : ∀ s → (Fin s → Carrier) → Carrier
sumᴷ s g = sum {s} g

colsum : ∀ {m} t → (Fin t → Col m) → Col m
colsum t f i = sumᴷ t (λ r → f r i)

δ : ∀ {n} → Fin n → Fin n → Carrier
δ = KB.I

sumᴷ-cong : ∀ s {f g : Fin s → Carrier} → (∀ i → f i ≈ g i) → sumᴷ s f ≈ sumᴷ s g
sumᴷ-cong s = sum-cong-≋ {s}

sumᴷ-zero : ∀ s (f : Fin s → Carrier) → (∀ i → f i ≈ 0#) → sumᴷ s f ≈ 0#
sumᴷ-zero s = sum-zeros {s}

-- Σₛ cₛ·δₛₜ = cₜ
sumᴷ-δ : ∀ {n} (c : Fin n → Carrier) (t : Fin n) → sumᴷ n (λ s → c s * δ s t) ≈ c t
sumᴷ-δ c t = KB.delta-right t c

module _ {m : ℕ} where
  open CoordinateSystem {V = Col m} _≋_ _⊞_ O _·_ (λ _ → +-identityˡ 0#) public
    using (Sys; module Sys; module Derived; dimension-mono; dimension-≤; dimension-unique)
