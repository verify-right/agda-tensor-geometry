{-# OPTIONS --safe --without-K #-}
-- Joint grades of tensor products of filtrations that are split on a common apartment.
--
-- `Lattice.TensorPairing` proves Cornut's formula (5.2) for the *table* m ⊗ n. This module identifies that table with
-- the joint grades of actual filtrations, under the hypothesis that makes the identification true: both pairs of
-- filtrations are split along a common apartment, that is, each pair is spanned by one family of atoms
-- (`HN.Apartment`: atom a lies in piece ι a of the first filtration and κ a of the second), and the two factors
-- are indexed independently.
--
-- The atoms of the tensor product are then the pairs (a, b), with
--     ι⊗ (a, b) = (ι a, ι′ b),   κ⊗ (a, b) = (κ a, κ′ b),
-- so the cell (i,k),(j,l) of the tensor contains mᵢⱼ·n′ₖₗ atoms, which is exactly the tensor table. Hence for every
-- cell function F
--     Σ_{(i,k),(j,l)} mᵢⱼ nₖₗ F(i,j,k,l) = Σ_{a<ℓ} Σ_{b<ℓ′} F(ι a, κ a, ι′ b, κ′ b)      (`tensor-cells-to-atoms`),
-- and with grades that add, hᵢ + h′ₖ against gⱼ + g′ₗ, the tensor pairing is the atom sum of the products of grade
-- differences (`tensor-pair-atoms`); combined with `Lattice.TensorPairing.tensor-pair` this proves Cornut's identity
-- for the joint grades of the tensor filtrations themselves (`tensor-pair-split`), not only for abstract tables.
--
-- Hypotheses, stated: the two tables count the atoms of a common apartment (`count`, `count′`), which holds for
-- filtration pairs with a common adapted basis (`Presentation.AdaptedBasis`, `Algebra.AdaptedDistributive`) and fails
-- for general pairs of filtrations. Nothing here identifies the lattice-level tensor product of two arbitrary
-- filtered objects; grade additivity on atoms is an assumption about the chosen tensor filtration.
-- Reference: C. Cornut, "Mazur's Inequality and Laffaille's Theorem", formula (5.2).
module Lattice.TensorApartment where

open import Data.Nat.Base as ℕ using (ℕ) renaming (_<_ to _<ₙ_)
open import Data.Integer.Base using (ℤ; +_; _+_; _*_; _-_)
import Data.Integer.Properties as ZP
open import Data.Integer.Tactic.RingSolver using (solve-∀)
open import Relation.Binary.PropositionalEquality as PE using (_≡_)
open import Finite.SumZ
open import HN.Apartment using (δ₀; module Reindex)
open import Lattice.TensorPairing using (sum2; sum4; tpair; tensor-pair; total; deg; degᶜ; pair)

module _ (p q p′ q′ ℓ ℓ′ : ℕ) (ι κ ι′ κ′ : ℕ → ℕ)
  (ι<p : ∀ a → a <ₙ ℓ → ι a <ₙ p) (κ<q : ∀ a → a <ₙ ℓ → κ a <ₙ q)
  (ι′<p : ∀ b → b <ₙ ℓ′ → ι′ b <ₙ p′) (κ′<q : ∀ b → b <ₙ ℓ′ → κ′ b <ₙ q′)
  (m n : ℕ → ℕ → ℕ)
  (count : ∀ i j → i <ₙ p → j <ₙ q → + m i j ≡ sumZ ℓ (λ a → δ₀ (ι a) i * δ₀ (κ a) j))
  (count′ : ∀ k l → k <ₙ p′ → l <ₙ q′ → + n k l ≡ sumZ ℓ′ (λ b → δ₀ (ι′ b) k * δ₀ (κ′ b) l))
  where

  private
    module A = Reindex p q ℓ ι κ ι<p κ<q
    module B = Reindex p′ q′ ℓ′ ι′ κ′ ι′<p κ′<q

    regroup : ∀ a b f → + (a ℕ.* b) * f ≡ + a * (+ b * f)
    regroup a b f = PE.trans (PE.cong (_* f) (ZP.pos-* a b)) (assoc (+ a) (+ b) f)
      where assoc : ∀ x y z → x * y * z ≡ x * (y * z)
            assoc = solve-∀

  -- The tensor cell (i,k),(j,l) holds mᵢⱼ·nₖₗ atoms, so a weighted sum over tensor cells is a double atom sum.
  tensor-cells-to-atoms : (F : ℕ → ℕ → ℕ → ℕ → ℤ) →
    sum4 p q p′ q′ (λ i j k l → + (m i j ℕ.* n k l) * F i j k l)
    ≡ sumZ ℓ (λ a → sumZ ℓ′ (λ b → F (ι a) (κ a) (ι′ b) (κ′ b)))
  tensor-cells-to-atoms F = PE.trans
    (sumZ-cong p λ i _ → sumZ-cong q λ j _ → PE.trans
      (sumZ-cong p′ λ k _ → sumZ-cong q′ λ l _ → regroup (m i j) (n k l) (F i j k l))
      (PE.trans (sumZ-cong p′ λ k _ → sumZ-scale q′ (+ m i j) (λ l → + n k l * F i j k l))
        (sumZ-scale p′ (+ m i j) (λ k → sumZ q′ (λ l → + n k l * F i j k l)))))
    (PE.trans
      (sumZ-cong p λ i _ → sumZ-cong q λ j _ → PE.cong (+ m i j *_) (B.cells-to-atoms n (λ k l → F i j k l) count′))
      (A.cells-to-atoms m (λ i j → sumZ ℓ′ (λ b → F i j (ι′ b) (κ′ b))) count))

  -- The tensor pairing of the joint grades is the atom sum of the products of grade differences.
  tensor-pair-atoms : (h h′ g g′ : ℕ → ℤ) →
    tpair p q p′ q′ m n h h′ g g′
    ≡ sumZ ℓ (λ a → sumZ ℓ′ (λ b → (h (ι a) + h′ (ι′ b)) * (g (κ a) + g′ (κ′ b))))
  tensor-pair-atoms h h′ g g′ = PE.trans
    (sumZ-cong p λ i _ → sumZ-cong q λ j _ → sumZ-cong p′ λ k _ → sumZ-cong q′ λ l _ →
      PE.trans (PE.cong (λ z → z * (h i + h′ k) * (g j + g′ l)) (PE.sym (ZP.pos-* (m i j) (n k l))))
        (reassoc (+ (m i j ℕ.* n k l)) (h i + h′ k) (g j + g′ l)))
    (tensor-cells-to-atoms (λ i j k l → (h i + h′ k) * (g j + g′ l)))
    where reassoc : ∀ w x y → w * x * y ≡ w * (x * y)
          reassoc = solve-∀

  -- Cornut's identity (5.2) for the joint grades of filtrations split on a common apartment.
  tensor-pair-split : (h h′ g g′ : ℕ → ℤ) →
    sumZ ℓ (λ a → sumZ ℓ′ (λ b → (h (ι a) + h′ (ι′ b)) * (g (κ a) + g′ (κ′ b))))
    ≡ total p′ q′ n * pair p q m h g + total p q m * pair p′ q′ n h′ g′
      + deg p q m h * degᶜ p′ q′ n g′ + degᶜ p q m g * deg p′ q′ n h′
  tensor-pair-split h h′ g g′ =
    PE.trans (PE.sym (tensor-pair-atoms h h′ g g′)) (tensor-pair p q p′ q′ m n h h′ g g′)
