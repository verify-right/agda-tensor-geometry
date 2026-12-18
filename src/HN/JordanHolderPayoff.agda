{-# OPTIONS --safe --without-K #-}
-- Jordan–Hölder for slope payoffs, by reduction to unrefinable chains in a sublattice.
--
-- The payoff E takes values in any partially ordered monoid G (`Algebra.PoMonoid`): ℤ, ℤ², a lexicographic
-- group. Only supermodularity and E ≤ ε are used, so neither a total order nor inverses in G are needed; the
-- lattice side needs a strict ℕ-valuation (rank) and a decidable order. `Presentation.PoPayoffExample`
-- instantiates the theorem at ℤ and at the partially ordered ℤ × ℤ.
--
-- Setting (integer instance): a lattice with a strict ℕ-valuation ρ (rank), decidable order, and a supermodular integer degree
-- D. The cross-multiplied defect E x = ρ⊤·(D x − D⊥) − (D⊤ − D⊥)·ρ′ x, with ρ′ x = ρ x − ρ⊥ via ρ x, is
-- supermodular; semistability of [⊥,⊤] says E ≤ 0. Elements with E x = 0 (slope equal to the total
-- slope) form a sublattice Z (`Z-∨`, `Z-∧`): E(x∨y) + E(x∧y) ≥ E x + E y = 0 with both terms ≤ 0.
-- A Jordan–Hölder filtration (Chen–Jeannin, `JordanHolder/Defs.lean`) is a chain ⊥ = c₀ < … < cₙ = ⊤
-- whose steps have the total slope and are stable: an intermediate point of a step has strictly smaller
-- slope, i.e. it is not in Z. These are exactly unrefinable chains in Z, so `HN.JordanHolderUnrefinable`
-- gives `jordan-hölder`: two Jordan–Hölder filtrations have the same length.
-- Source: Chen–Jeannin, Harder–Narasimhan games, `JordanHolderFiltration.length_eq`, specialised to the
-- rank–degree slope with integer data; the proof here is the sublattice reduction, not the Lean argument.
open import Relation.Binary.Lattice.Bundles using (Lattice)
module HN.JordanHolderPayoff {c ℓ₁ ℓ₂} (L : Lattice c ℓ₁ ℓ₂) where

open Lattice L renaming (Carrier to A)
open import Level using (_⊔_)
open import Algebra.PoMonoid using (PoMonoid)
open import Data.Nat.Base using (ℕ)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Relation.Nullary using (Dec)
open import Relation.Binary.PropositionalEquality as PE using (_≡_)
open import Relation.Binary.Lattice.Structures using (IsLattice)
open import Relation.Binary.Structures using (IsPartialOrder; IsPreorder; IsEquivalence)
open import Lattice.Valued L using (Valuation; Strict; module Valuation; val-cong)
import HN.JordanHolderUnrefinable as JHU
import HN.StablePayoff L as SP
import Lattice.Valued

module Core {g ℓ} (G : PoMonoid g ℓ) (let open PoMonoid G using (Carrier; _+_; ε) renaming (_≤_ to _≤ᴳ_))
            (E : A → Carrier) (E-super : ∀ x y → E x + E y ≤ᴳ E (x ∨ y) + E (x ∧ y))
            (semistable : ∀ x → E x ≤ᴳ ε)
            (V : Valuation) (strict : Strict V) (dec : ∀ a b → Dec (a ≤ b)) where
  open import Relation.Binary.Lattice.Bundles using () renaming (Lattice to Lat)
  -- The sublattice of payoff-zero elements, and its closure under join and meet, come from
  -- `HN.StablePayoff`: they need neither the valuation nor the decidable order.
  open SP.Core G E E-super semistable using (Zero; Z-∨∧)

  Zc = Σ A Zero

  ZL : Lat (c ⊔ g) ℓ₁ ℓ₂
  ZL = record
    { Carrier = Zc ; _≈_ = λ p q → proj₁ p ≈ proj₁ q ; _≤_ = λ p q → proj₁ p ≤ proj₁ q
    ; _∨_ = λ p q → (proj₁ p ∨ proj₁ q) , proj₁ (Z-∨∧ (proj₂ p) (proj₂ q))
    ; _∧_ = λ p q → (proj₁ p ∧ proj₁ q) , proj₂ (Z-∨∧ (proj₂ p) (proj₂ q))
    ; isLattice = record
      { isPartialOrder = record
        { isPreorder = record
          { isEquivalence = record { refl = Eq.refl ; sym = Eq.sym ; trans = Eq.trans }
          ; reflexive = reflexive ; trans = trans }
        ; antisym = antisym }
      ; supremum = λ p q → x≤x∨y _ _ , y≤x∨y _ _ , λ r → ∨-least
      ; infimum = λ p q → x∧y≤x _ _ , x∧y≤y _ _ , λ r → ∧-greatest } }

  open Valuation V
  ZV : Lattice.Valued.Valuation ZL
  ZV = record { val = λ p → val (proj₁ p) ; val-mono = val-mono ; modular = λ p q → modular (proj₁ p) (proj₁ q) }

  module J = JHU.Core ZL ZV strict (λ p q → dec (proj₁ p) (proj₁ q))

  -- Jordan–Hölder filtrations, phrased in the base lattice: chains in Z whose steps admit no
  -- intermediate point of the same slope.
  Stable : Zc → Zc → Set (c ⊔ g ⊔ ℓ₂)
  Stable p q = J.Unref p q

  jordan-hölder : ∀ {a b m n} → J.Chain a b m → J.Chain a b n → m ≡ n
  jordan-hölder = J.jordan-hölder
