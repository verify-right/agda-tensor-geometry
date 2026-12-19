{-# OPTIONS --safe --without-K #-}
-- Rearrangement inequality for joint-grade tables, in cumulative form.
--
-- Let r i j = Σ_{i′ ≥ i, j′ ≥ j} wᵢ′ⱼ′ with wᵢⱼ ≥ 0 be the cumulative table of a joint-grade table w (for two chains
-- F, G: r i j = dim (Fᵢ ∩ Gⱼ)).  Its margins are Rᵢ = r i 0 and Cⱼ = r 0 j, its total is N = r 0 0.  The Fréchet bounds
--   max(0, Rᵢ + Cⱼ − N) ≤ r i j ≤ min(Rᵢ, Cⱼ)
-- give the two extremal tables `lower` (antitone coupling) and `upper` (comonotone coupling) with the same margins.
-- For nondecreasing weights γ, δ, `Lattice.PairingMonotone.pair-monotone` yields
--   pair γ δ lower ≤ pair γ δ r ≤ pair γ δ upper.
-- This is the rearrangement inequality Σ γᵢ δ_σ(i) ≤ Σ γᵢ δᵢ for the weighted (multiplicity) case.
-- Source for the inequality itself: Hardy–Littlewood–Pólya, Inequalities, Thm. 368; the Fréchet bounds are due to
-- M. Fréchet (1951), Sur les tableaux de corrélation dont les marges sont données.
module Lattice.Rearrangement where

open import Data.Nat.Base using (ℕ)
open import Data.Integer.Base as ℤ using (ℤ; _+_; _-_; _≤_; 0ℤ; _⊓_; _⊔_)
import Data.Integer.Properties as ZP
open import Data.Integer.Tactic.RingSolver using (solve-∀)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂)
open import Lattice.PairingMonotone using (pair; pair-monotone; Δ)

-- Fréchet-bounded cumulative table with vanishing far boundary.
record Frechet (p q : ℕ) (r : ℕ → ℕ → ℤ) : Set where
  field
    nonneg : ∀ i j → 0ℤ ≤ r i j
    ≤row   : ∀ i j → r i j ≤ r i 0
    ≤col   : ∀ i j → r i j ≤ r 0 j
    lowerB : ∀ i j → r i 0 + r 0 j - r 0 0 ≤ r i j
    farRow : ∀ j → r p j ≡ 0ℤ
    farCol : ∀ i → r i q ≡ 0ℤ

module _ (r : ℕ → ℕ → ℤ) where
  lower upper : ℕ → ℕ → ℤ
  lower i j = 0ℤ ⊔ (r i 0 + r 0 j - r 0 0)
  upper i j = r i 0 ⊓ r 0 j

private
  cancel : ∀ a x → a + x - a ≡ x
  cancel = solve-∀
  cancel′ : ∀ x a → x + a - a ≡ x
  cancel′ = solve-∀
  zl : ∀ x → 0ℤ + x ≡ x
  zl = solve-∀
  sub-zero : ∀ x → x ≤ 0ℤ → x ≤ 0ℤ
  sub-zero x h = h
  ⊔-nn : ∀ {x} → 0ℤ ≤ x → 0ℤ ⊔ x ≡ x
  ⊔-nn = ZP.i≤j⇒i⊔j≡j
  ⊔-np : ∀ {x} → x ≤ 0ℤ → 0ℤ ⊔ x ≡ 0ℤ
  ⊔-np = ZP.i≥j⇒i⊔j≡i
  ⊓-le : ∀ {x y} → x ≤ y → x ⊓ y ≡ x
  ⊓-le = ZP.i≤j⇒i⊓j≡i
  ⊓-ge : ∀ {x y} → y ≤ x → x ⊓ y ≡ y
  ⊓-ge = ZP.i≥j⇒i⊓j≡j
  sub≤ : ∀ {x y} → x ≤ y → x - y ≤ 0ℤ
  sub≤ h = ZP.i≤j⇒i-j≤0 h

module _ {p q : ℕ} {r : ℕ → ℕ → ℤ} (F : Frechet p q r) where
  open Frechet F

  -- r ≥ lower, with the same boundary.
  lower≤ : ∀ i j → lower r i j ≤ r i j
  lower≤ i j = ZP.⊔-lub (nonneg i j) (lowerB i j)

  ≤upper : ∀ i j → r i j ≤ upper r i j
  ≤upper i j = ZP.⊓-glb (≤row i j) (≤col i j)

  -- margins: r i 0 ≤ r 0 0 and r 0 j ≤ r 0 0.
  row≤N : ∀ i → r i 0 ≤ r 0 0
  row≤N i = ≤col i 0
  col≤N : ∀ j → r 0 j ≤ r 0 0
  col≤N j = ≤row 0 j

  lower-0j : ∀ j → r 0 j ≡ lower r 0 j
  lower-0j j = sym (trans (cong (0ℤ ⊔_) (cancel (r 0 0) (r 0 j))) (⊔-nn (nonneg 0 j)))
  lower-i0 : ∀ i → r i 0 ≡ lower r i 0
  lower-i0 i = sym (trans (cong (0ℤ ⊔_) (cancel′ (r i 0) (r 0 0))) (⊔-nn (nonneg i 0)))
  lower-pj : ∀ j → r p j ≡ lower r p j
  lower-pj j = trans (farRow j) (sym (trans (cong (λ z → 0ℤ ⊔ (z + r 0 j - r 0 0)) (farRow 0))
    (⊔-np (ZP.i≤j⇒i-j≤0 (subst₀ (col≤N j))))))
    where subst₀ : ∀ {a b : ℤ} → a ≤ b → 0ℤ + a ≤ b
          subst₀ {a} {b} h = ZP.≤-trans (ZP.≤-reflexive (zl a)) h
  lower-iq : ∀ i → r i q ≡ lower r i q
  lower-iq i = trans (farCol i) (sym (trans (cong (λ z → 0ℤ ⊔ (r i 0 + z - r 0 0)) (farCol 0))
    (⊔-np (ZP.i≤j⇒i-j≤0 (ZP.≤-trans (ZP.≤-reflexive (ZP.+-identityʳ (r i 0))) (row≤N i))))))

  upper-0j : ∀ j → upper r 0 j ≡ r 0 j
  upper-0j j = ⊓-ge (col≤N j)
  upper-i0 : ∀ i → upper r i 0 ≡ r i 0
  upper-i0 i = ⊓-le (row≤N i)
  upper-pj : ∀ j → upper r p j ≡ r p j
  upper-pj j = trans (cong (_⊓ r 0 j) (farRow 0))
    (trans (⊓-le (nonneg 0 j)) (sym (farRow j)))
  upper-iq : ∀ i → upper r i q ≡ r i q
  upper-iq i = trans (cong (r i 0 ⊓_) (farCol 0))
    (trans (⊓-ge (nonneg i 0)) (sym (farCol i)))

  -- Rearrangement inequality: antitone ≤ any coupling ≤ comonotone, for nondecreasing weights.
  module _ (γ δ : ℕ → ℤ) (hγ : ∀ i → 0ℤ ≤ Δ γ i) (hδ : ∀ j → 0ℤ ≤ Δ δ j) where
    pair-lower : pair p q γ δ (lower r) ≤ pair p q γ δ r
    pair-lower = pair-monotone p q γ δ r (lower r) lower-0j lower-i0 lower-pj lower-iq hγ hδ lower≤

    pair-upper : pair p q γ δ r ≤ pair p q γ δ (upper r)
    pair-upper = pair-monotone p q γ δ (upper r) r upper-0j upper-i0 upper-pj upper-iq hγ hδ ≤upper
