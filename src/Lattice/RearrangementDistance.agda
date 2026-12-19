{-# OPTIONS --safe --without-K #-}
-- Extremal distances between filtrations of prescribed types.
--
-- `Lattice.Polarization.polarization` writes the squared distance of two graded filtrations as
--     D² = ‖h‖²ʳ + ‖g‖²ᶜ − 2·pair,
-- where the two norms depend only on the grades and the margins (the types of the two filtrations), and the pairing
-- depends on the coupling, that is, on the joint-grade table. `Lattice.Rearrangement` brackets the pairing between
-- the antitone and comonotone couplings of the given margins. Therefore, among all couplings with prescribed margins:
--     * the squared distance is largest for the antitone coupling `lower` (`distance-max`),
--     * and smallest for the comonotone coupling `upper` (`distance-min`).
-- The statement is for any quantity of the shape C(margins) − 2·pair, since the extremal tables have the same margins
-- as r (`Lattice.Rearrangement.lower-i0`, `lower-0j`, `upper-i0`, `upper-0j`); D² is the instance C = ‖h‖²ʳ + ‖g‖²ᶜ.
-- The bound is on the numerical tables only: it does not assert that a filtration realizing the extremal coupling
-- exists in a given lattice. Realizability of a prescribed table is `Lattice.FlagTableRealization`.
-- Reference: Hardy–Littlewood–Pólya, Inequalities, Theorem 368 (rearrangement); C. Cornut, "Mazur's Inequality and
-- Laffaille's Theorem", §5 (distances between filtrations).
module Lattice.RearrangementDistance where

open import Data.Nat.Base using (ℕ)
open import Data.Integer.Base as ℤ using (ℤ; +_; _+_; _-_; _*_; _≤_; 0ℤ)
import Data.Integer.Properties as ZP
open import Data.Integer.Tactic.RingSolver using (solve-∀)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂)
open import Lattice.PairingMonotone using (pair; Δ)
import Lattice.Rearrangement as R
open R using (Frechet; lower; upper)

private
  -- Doubling is monotone, so subtracting twice the pairing is antitone.
  anti : ∀ {x y} C → x ≤ y → C - (+ 2) * y ≤ C - (+ 2) * x
  anti {x} {y} C h = ZP.+-monoʳ-≤ C (ZP.neg-mono-≤ (ZP.≤-trans (ZP.≤-reflexive (comm (+ 2) x))
    (ZP.≤-trans (ZP.*-monoʳ-≤-nonNeg (+ 2) h) (ZP.≤-reflexive (comm y (+ 2))))))
    where comm : ∀ a b → a * b ≡ b * a
          comm = solve-∀

module _ {p q : ℕ} {r : ℕ → ℕ → ℤ} (F : Frechet p q r)
  (γ δ : ℕ → ℤ) (hγ : ∀ i → 0ℤ ≤ Δ γ i) (hδ : ∀ j → 0ℤ ≤ Δ δ j)
  -- the margin-dependent part of the squared distance: the two norms, which depend on the margins pointwise
  (C : (ℕ → ℤ) → (ℕ → ℤ) → ℤ)
  (C-cong : ∀ {f g f′ g′ : ℕ → ℤ} → (∀ i → f i ≡ f′ i) → (∀ j → g j ≡ g′ j) → C f g ≡ C f′ g′) where

  -- A squared distance: constant on the margins, minus twice the pairing.
  d² : (ℕ → ℕ → ℤ) → ℤ
  d² t = C (λ i → t i 0) (λ j → t 0 j) - (+ 2) * pair p q γ δ t

  private
    Cr : ℤ
    Cr = C (λ i → r i 0) (λ j → r 0 j)

    margins : ∀ (t : ℕ → ℕ → ℤ) → (∀ i → r i 0 ≡ t i 0) → (∀ j → r 0 j ≡ t 0 j) →
      C (λ i → r i 0) (λ j → r 0 j) ≡ C (λ i → t i 0) (λ j → t 0 j)
    margins t ei ej = C-cong ei ej

  distance-max : d² r ≤ d² (lower r)
  distance-max = ZP.≤-trans (anti Cr (R.pair-lower F γ δ hγ hδ))
    (ZP.≤-reflexive (cong (λ z → z - (+ 2) * pair p q γ δ (lower r))
      (margins (lower r) (R.lower-i0 F) (R.lower-0j F))))

  distance-min : d² (upper r) ≤ d² r
  distance-min = ZP.≤-trans
    (ZP.≤-reflexive (cong (λ z → z - (+ 2) * pair p q γ δ (upper r))
      (sym (margins (upper r) (λ i → sym (R.upper-i0 F i)) (λ j → sym (R.upper-0j F j))))))
    (anti Cr (R.pair-upper F γ δ hγ hδ))
