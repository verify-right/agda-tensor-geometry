{-# OPTIONS --safe --without-K #-}
-- Exponent vectors: the lattice (Fin k → ℕ) with pointwise order, max and min,
-- valued by the sum of the entries.
-- This is the divisor lattice of a number with k prime factors, written by
-- exponents (gcd = pointwise min, lcm = pointwise max). Then
--   rel a b = Σ_i (max(a_i,b_i) ∸ b_i) = Σ_i (a_i ∸ b_i),
-- the multiplicative index [lcm(a,b) : b] taken in exponent form, and
-- dist a b = Σ_i |a_i − b_i|, the prime-factorization metric on divisors.
-- Only the first form is by definition; the termwise simplification
-- max x y ∸ y = x ∸ y is not formalized here.
-- All laws of `Lattice.Valued` follow from the modular identity
-- max x y + min x y = x + y on ℕ.
open import Data.Nat.Base using (ℕ)
module Lattice.ExponentVectors (k : ℕ) where

open import Data.Nat.Base using (ℕ; zero; suc; _+_; _⊔_; _⊓_; _≤_)
open import Data.Nat.Properties
open import Data.Fin.Base using (Fin) renaming (zero to fz; suc to fs)
open import Relation.Binary.PropositionalEquality as P using (_≡_)
open import Relation.Binary.Lattice.Bundles using (Lattice)
open import Relation.Binary.Lattice.Structures using (IsLattice)
open import Relation.Binary.Structures using (IsEquivalence; IsPartialOrder; IsPreorder)
open import Data.Product.Base using (_,_)

Exp : Set
Exp = Fin k → ℕ

infix 4 _≈_ _⊑_
_≈_ _⊑_ : Exp → Exp → Set
f ≈ g = ∀ i → f i ≡ g i
f ⊑ g = ∀ i → f i ≤ g i

_∨ᵉ_ _∧ᵉ_ : Exp → Exp → Exp
(f ∨ᵉ g) i = f i ⊔ g i
(f ∧ᵉ g) i = f i ⊓ g i

isLattice : IsLattice _≈_ _⊑_ _∨ᵉ_ _∧ᵉ_
isLattice = record
  { isPartialOrder = record
    { isPreorder = record
      { isEquivalence = record { refl = λ _ → P.refl ; sym = λ e i → P.sym (e i) ; trans = λ e e′ i → P.trans (e i) (e′ i) }
      ; reflexive = λ e i → ≤-reflexive (e i)
      ; trans = λ h h′ i → ≤-trans (h i) (h′ i) }
    ; antisym = λ h h′ i → ≤-antisym (h i) (h′ i) }
  ; supremum = λ f g → (λ i → m≤m⊔n (f i) (g i)) , (λ i → m≤n⊔m (f i) (g i)) , (λ h hf hg i → ⊔-lub (hf i) (hg i))
  ; infimum  = λ f g → (λ i → m⊓n≤m (f i) (g i)) , (λ i → m⊓n≤n (f i) (g i)) , (λ h hf hg i → ⊓-glb (hf i) (hg i))
  }

L : Lattice _ _ _
L = record { Carrier = Exp ; _≈_ = _≈_ ; _≤_ = _⊑_ ; _∨_ = _∨ᵉ_ ; _∧_ = _∧ᵉ_ ; isLattice = isLattice }

total : ∀ {n} → (Fin n → ℕ) → ℕ
total {zero}  f = 0
total {suc n} f = f fz + total (λ i → f (fs i))

total-mono : ∀ {n} {f g : Fin n → ℕ} → (∀ i → f i ≤ g i) → total f ≤ total g
total-mono {zero}  h = z≤n where open import Data.Nat.Base using (z≤n)
total-mono {suc n} h = +-mono-≤ (h fz) (total-mono (λ i → h (fs i)))

max+min : ∀ a b → a ⊔ b + a ⊓ b ≡ a + b
max+min zero b = +-identityʳ b
max+min (suc a) zero = P.refl
max+min (suc a) (suc b) = P.trans (P.cong suc (P.trans (+-suc (a ⊔ b) (a ⊓ b)) (P.cong suc (max+min a b)))) (P.cong suc (P.sym (+-suc a b)))
  where open import Data.Nat.Base using (suc)

total-modular : ∀ {n} (f g : Fin n → ℕ) → total (λ i → f i ⊔ g i) + total (λ i → f i ⊓ g i) ≡ total f + total g
total-modular {zero} f g = P.refl
total-modular {suc n} f g =
  P.trans (regroup (f fz ⊔ g fz) (T (λ i → f (fs i) ⊔ g (fs i))) (f fz ⊓ g fz) (T (λ i → f (fs i) ⊓ g (fs i))))
  (P.trans (P.cong₂ _+_ (max+min (f fz) (g fz)) (total-modular (λ i → f (fs i)) (λ i → g (fs i))))
           (P.sym (regroup (f fz) (T (λ i → f (fs i))) (g fz) (T (λ i → g (fs i))))))
  where
  T = total {n}
  open import Data.Nat.Solver using (module +-*-Solver)
  regroup : ∀ p P q Q → (p + P) + (q + Q) ≡ (p + q) + (P + Q)
  regroup = +-*-Solver.solve 4 (λ p P q Q → (p :+ P) :+ (q :+ Q) := (p :+ q) :+ (P :+ Q)) P.refl
    where open +-*-Solver

open import Lattice.Valued L

exponent-valuation : Valuation
exponent-valuation = record
  { val = total
  ; val-mono = total-mono
  ; modular = total-modular
  }

-- Divisors of 12 = 2²·3 and 18 = 2·3² as exponent vectors over the primes (2,3):
