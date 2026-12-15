{-# OPTIONS --safe --without-K #-}
-- Modular ℕ-valued lattices and the relative size rel a b = val (a ∨ b) − val b.
--
-- A valuation on a lattice is a monotone map val : L → ℕ with the modular
-- identity val (a ∨ b) + val (a ∧ b) = val a + val b. Examples: dimension on
-- the subspace lattice of a finite-dimensional vector space; log-cardinality
-- on subgroups of a finite abelian group (|A+B||A∩B| = |A||B|), written
-- additively in an exponent.
-- The relative size rel a b = val (a ∨ b) − val b = val a − val (a ∧ b)
-- measures how far a exceeds b. Results: zero exactly on inclusion up to
-- val, monotone in a, antitone in b, the directed triangle inequality
-- rel a c ≤ rel a b + rel b c, and contraction under joins and meets.
-- Source: `ValuedLattice`, `rel`, `rel_triangle`, `rel_inf_le`, `rel_sup_le`
-- (alpoge-lean-deobfuscated, Edition/P/Auxiliary/V/ValuedModularLatticesAndCompleteness.lean;
-- reading edition, to be traced to the verified original). Here the valuation
-- is ℕ-valued, so no real analysis or completeness is involved.
open import Relation.Binary.Lattice.Bundles using (Lattice)
module Lattice.Valued {c ℓ₁ ℓ₂} (L : Lattice c ℓ₁ ℓ₂) where

open Lattice L renaming (Carrier to A)
open import Level using (_⊔_)
open import Data.Nat.Base using (ℕ; _+_; _∸_) renaming (_≤_ to _≤ₙ_)
open import Data.Nat.Properties
import Relation.Binary.PropositionalEquality as P
open P using (_≡_)

record Valuation : Set (c ⊔ ℓ₁ ⊔ ℓ₂) where
  field
    val      : A → ℕ
    val-mono : ∀ {a b} → a ≤ b → val a ≤ₙ val b
    modular  : ∀ a b → val (a ∨ b) + val (a ∧ b) ≡ val a + val b

module _ (V : Valuation) where
  open Valuation V

  -- The core of the triangle inequality.
  core : ∀ a b c → val (a ∨ c) + val b ≤ₙ val (a ∨ b) + val (b ∨ c)
  core a b c = ≤-trans (+-mono-≤ (val-mono a∨c≤) (val-mono b≤)) (≤-reflexive (modular (a ∨ b) (b ∨ c)))
    where
    a∨c≤ : (a ∨ c) ≤ ((a ∨ b) ∨ (b ∨ c))
    a∨c≤ = ∨-least (trans (x≤x∨y a b) (x≤x∨y (a ∨ b) (b ∨ c))) (trans (y≤x∨y b c) (y≤x∨y (a ∨ b) (b ∨ c)))
    b≤ : b ≤ ((a ∨ b) ∧ (b ∨ c))
    b≤ = ∧-greatest (y≤x∨y a b) (x≤x∨y b c)

  rel : A → A → ℕ
  rel a b = val (a ∨ b) ∸ val b

  -- Natural-number arithmetic behind the triangle inequality.
  tri-nat : ∀ X Y Z b c → X + b ≤ₙ Y + Z → b ≤ₙ Y → c ≤ₙ Z → X ∸ c ≤ₙ (Y ∸ b) + (Z ∸ c)
  tri-nat X Y Z b c h hb hc = m≤n+o⇒m∸n≤o X c (+-cancelʳ-≤ b X _ step)
    where
    open import Data.Nat.Solver using (module +-*-Solver)
    u = Y ∸ b
    w = Z ∸ c
    Y≡ : u + b ≡ Y
    Y≡ = m∸n+n≡m hb
    Z≡ : w + c ≡ Z
    Z≡ = m∸n+n≡m hc
    comm : (u + b) + (w + c) ≡ (c + (u + w)) + b
    comm = +-*-Solver.solve 4 (λ u b w c → (u :+ b) :+ (w :+ c) := (c :+ (u :+ w)) :+ b) P.refl u b w c
      where open +-*-Solver
    step : X + b ≤ₙ (c + (u + w)) + b
    step = ≤-trans h (≤-trans (≤-reflexive (sym′ (cong₂′ Y≡ Z≡))) (≤-reflexive comm))
      where
      sym′ : ∀ {x y : ℕ} → x ≡ y → y ≡ x
      sym′ P.refl = P.refl
      cong₂′ : ∀ {x x′ y y′ : ℕ} → x ≡ x′ → y ≡ y′ → x + y ≡ x′ + y′
      cong₂′ P.refl P.refl = P.refl

  rel-triangle : ∀ a b c → rel a c ≤ₙ rel a b + rel b c
  rel-triangle a b c = tri-nat (val (a ∨ c)) (val (a ∨ b)) (val (b ∨ c)) (val b) (val c)
    (core a b c) (val-mono (y≤x∨y a b)) (val-mono (y≤x∨y b c))

  rel-zero : ∀ {a b} → a ≤ b → rel a b ≡ 0
  rel-zero {a} {b} h = m≤n⇒m∸n≡0 (val-mono (∨-least h (reflexive Eq.refl)))
