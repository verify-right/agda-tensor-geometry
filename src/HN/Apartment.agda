{-# OPTIONS --safe --without-K #-}
-- Common apartments of two flags: reindexing double sums over joint cells as sums over atoms.
--
-- Atoms k < ℓ lie in piece ι k of the first flag and piece κ k of the second, so the joint
-- multiplicity of the cell (i, j) is the number of atoms in it:
--     mᵢⱼ = Σ_k [ι k = i][κ k = j].
-- Then, for any F : cells → ℤ,   Σᵢⱼ mᵢⱼ F(i,j) = Σ_k F(ι k, κ k)          (`cells-to-atoms`),
-- and a ℤ-valued Δ that is additive over atoms, Δ(Cᵢ₊₁) − Δ(Cᵢ) = Σ_k [ι k = i] δ_k, gives
-- ID_Δ(C, g) = Σ_k g(ι k) δ_k                                              (`id-to-atoms`).
-- The hypotheses are about one pair of flags: they say both flags are spanned by one family of
-- atoms (a common apartment) on which Δ is a sum of weights. They do not hold for arbitrary
-- pairs of flags, nor for an arbitrary difference of degrees.
module HN.Apartment where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc) renaming (_<_ to _<ₙ_)
open import Data.Nat.Properties using (_≟_; <-cmp; <⇒≢; <⇒≱; ≤-pred)
open import Data.Integer.Base using (ℤ; +_; _+_; _-_; _*_; 0ℤ)
open import Data.Integer.Tactic.RingSolver
open import Data.Empty using (⊥-elim)
open import Relation.Nullary using (yes; no)
open import Relation.Binary using (tri<; tri≈; tri>)
open import Relation.Binary.PropositionalEquality as PE using (_≡_; _≢_)
open import Finite.SumZ

-- Kronecker delta
δ₀ : ℕ → ℕ → ℤ
δ₀ x y with x ≟ y
... | yes _ = + 1
... | no _ = + 0

δ-yes : ∀ {x y} → x ≡ y → δ₀ x y ≡ + 1
δ-yes {x} {y} e with x ≟ y
... | yes _ = PE.refl
... | no ne = ⊥-elim (ne e)

δ-no : ∀ {x y} → x ≢ y → δ₀ x y ≡ + 0
δ-no {x} {y} ne with x ≟ y
... | yes e = ⊥-elim (ne e)
... | no _ = PE.refl

sumZ-zeros : ∀ n (f : ℕ → ℤ) → (∀ i → i <ₙ n → f i ≡ 0ℤ) → sumZ n f ≡ 0ℤ
sumZ-zeros zero f _ = PE.refl
sumZ-zeros (suc n) f h = PE.trans (PE.cong₂ _+_ (sumZ-zeros n f (λ i lt → h i (Data.Nat.Properties.m<n⇒m<1+n lt))) (h n (Data.Nat.Properties.n<1+n n))) PE.refl

-- selection: Σ_{j<n} [c = j] xⱼ = x_c
select : ∀ n c (x : ℕ → ℤ) → c <ₙ n → sumZ n (λ j → δ₀ c j * x j) ≡ x c
select zero c x ()
select (suc n) c x lt with <-cmp c n
... | tri< c<n _ _ = PE.trans (PE.cong₂ _+_ (select n c x c<n) (PE.cong (_* x n) (δ-no (<⇒≢ c<n)))) (z (x c) (x n))
  where z : ∀ a b → a + 0ℤ * b ≡ a
        z = solve-∀
select (suc n) c x lt | tri≈ _ ce _ = PE.trans (PE.cong₂ _+_ zs one) (zero+ (x c))
  where
  z₀ : ∀ b → (+ 0) * b ≡ 0ℤ
  z₀ = solve-∀
  one* : ∀ b → (+ 1) * b ≡ b
  one* = solve-∀
  zero+ : ∀ b → 0ℤ + b ≡ b
  zero+ = solve-∀
  zs : sumZ n (λ j → δ₀ c j * x j) ≡ 0ℤ
  zs = sumZ-zeros n _ λ j j<n → PE.trans (PE.cong (_* x j) (δ-no (λ e → <⇒≢ j<n (PE.trans (PE.sym e) ce)))) (z₀ (x j))
  one : δ₀ c n * x n ≡ x c
  one = PE.trans (PE.cong (_* x n) (δ-yes ce)) (PE.trans (one* (x n)) (PE.cong x (PE.sym ce)))
select (suc n) c x lt | tri> _ _ n<c = ⊥-elim (<⇒≱ n<c (≤-pred lt))

module Reindex (p q ℓ : ℕ) (ι κ : ℕ → ℕ) (ι<p : ∀ k → k <ₙ ℓ → ι k <ₙ p) (κ<q : ∀ k → k <ₙ ℓ → κ k <ₙ q) where

  -- Σᵢⱼ mᵢⱼ F(i,j) = Σ_k F(ι k, κ k) when m counts atoms.
  cells-to-atoms : (m : ℕ → ℕ → ℕ) (F : ℕ → ℕ → ℤ) →
    (∀ i j → i <ₙ p → j <ₙ q → + m i j ≡ sumZ ℓ (λ k → δ₀ (ι k) i * δ₀ (κ k) j)) →
    sumZ p (λ i → sumZ q (λ j → + m i j * F i j)) ≡ sumZ ℓ (λ k → F (ι k) (κ k))
  cells-to-atoms m F count =
    PE.trans (sumZ-cong p λ i i<p → sumZ-cong q λ j j<q → term i j i<p j<q)
      (PE.trans (sumZ-cong p λ i _ → sumZ-swap q ℓ (λ j k → F i j * (δ₀ (ι k) i * δ₀ (κ k) j)))
        (PE.trans (sumZ-swap p ℓ (λ i k → sumZ q (λ j → F i j * (δ₀ (ι k) i * δ₀ (κ k) j))))
          (sumZ-cong ℓ λ k k<ℓ → atom k k<ℓ)))
    where
    term : ∀ i j → i <ₙ p → j <ₙ q → + m i j * F i j ≡ sumZ ℓ (λ k → F i j * (δ₀ (ι k) i * δ₀ (κ k) j))
    term i j i<p j<q = PE.trans (PE.cong (_* F i j) (count i j i<p j<q))
      (PE.trans (comm _ (F i j)) (PE.sym (sumZ-scale ℓ (F i j) (λ k → δ₀ (ι k) i * δ₀ (κ k) j))))
      where comm : ∀ x y → x * y ≡ y * x
            comm = solve-∀
    atom : ∀ k → k <ₙ ℓ → sumZ p (λ i → sumZ q (λ j → F i j * (δ₀ (ι k) i * δ₀ (κ k) j))) ≡ F (ι k) (κ k)
    atom k k<ℓ = PE.trans (sumZ-cong p λ i _ →
        PE.trans (sumZ-cong q λ j _ → r (F i j) (δ₀ (ι k) i) (δ₀ (κ k) j))
          (select q (κ k) (λ j → F i j * δ₀ (ι k) i) (κ<q k k<ℓ)))
      (PE.trans (sumZ-cong p λ i _ → r₂ (F i (κ k)) (δ₀ (ι k) i)) (select p (ι k) (λ i → F i (κ k)) (ι<p k k<ℓ)))
      where r : ∀ f a b → f * (a * b) ≡ b * (f * a)
            r = solve-∀
            r₂ : ∀ f a → f * a ≡ a * f
            r₂ = solve-∀

  -- Σ_{i<p} gᵢ·(Σ_k [ι k = i] δ_k) = Σ_k g(ι k) δ_k
  id-to-atoms : (g : ℕ → ℤ) (δ : ℕ → ℤ) →
    sumZ p (λ i → g i * sumZ ℓ (λ k → δ₀ (ι k) i * δ k)) ≡ sumZ ℓ (λ k → g (ι k) * δ k)
  id-to-atoms g δ =
    PE.trans (sumZ-cong p λ i _ → PE.sym (sumZ-scale ℓ (g i) (λ k → δ₀ (ι k) i * δ k)))
      (PE.trans (sumZ-swap p ℓ (λ i k → g i * (δ₀ (ι k) i * δ k)))
        (sumZ-cong ℓ λ k k<ℓ →
          PE.trans (sumZ-cong p λ i _ → r (g i) (δ₀ (ι k) i) (δ k)) (select p (ι k) (λ i → g i * δ k) (ι<p k k<ℓ))))
    where r : ∀ g a d → g * (a * d) ≡ a * (g * d)
          r = solve-∀

------------------------------------------------------------------------
-- Cauchy–Schwarz bound on a common apartment.
--
-- Suppose d² ≤ N·(ID_Δ(F₁,g₁) − ID_Δ(F₂,g₂)) (the stability inequality of `HN.StabilityFlags`),
-- both flags are spanned by the atoms k < ℓ, and Δ is additive over the atoms with weights δ_k.
-- Then d² = Σ_k uₖ² with uₖ = g₁(ι k) − g₂(κ k), the right side is N·Σ_k uₖδ_k, and
-- Cauchy–Schwarz (`Finite.CauchySchwarz.ratio-bound`) gives   d² ≤ N²·Σ_k δ_k².
-- Here g₁, g₂ are the grades N·slope of the normalised flags and Δ = D₁ − D₂ is unnormalised,
-- so the factor N² is the square of the normalisation N = N₁N₂ of `HN.StabilityFlags`.
open import Finite.CauchySchwarz using (ratio-bound)
import Lattice.Polarization as Pol
open import Data.Integer.Base using () renaming (_≤_ to _≤ᶻ_)

module Bound (p q ℓ : ℕ) (ι κ : ℕ → ℕ) (ι<p : ∀ k → k <ₙ ℓ → ι k <ₙ p) (κ<q : ∀ k → k <ₙ ℓ → κ k <ₙ q)
             (m : ℕ → ℕ → ℕ) (R S : ℕ → ℕ) (g₁ g₂ : ℕ → ℤ) (δ : ℕ → ℤ) (N : ℤ)
             (Δ-C₁ Δ-C₂ : ℕ → ℤ)   -- Δ along the two chains: Δ-Cᵢ i = Δ (Cᵢ i)
             (count : ∀ i j → i <ₙ p → j <ₙ q → + m i j ≡ sumZ ℓ (λ k → δ₀ (ι k) i * δ₀ (κ k) j))
             (add₁ : ∀ i → i <ₙ p → Δ-C₁ (suc i) - Δ-C₁ i ≡ sumZ ℓ (λ k → δ₀ (ι k) i * δ k))
             (add₂ : ∀ j → j <ₙ q → Δ-C₂ (suc j) - Δ-C₂ j ≡ sumZ ℓ (λ k → δ₀ (κ k) j * δ k)) where
  module R₁ = Reindex p q ℓ ι κ ι<p κ<q
  module R₂ = Reindex q p ℓ κ ι κ<q ι<p

  ID₁ ID₂ : ℤ
  ID₁ = sumZ p (λ i → g₁ i * (Δ-C₁ (suc i) - Δ-C₁ i))
  ID₂ = sumZ q (λ j → g₂ j * (Δ-C₂ (suc j) - Δ-C₂ j))

  u : ℕ → ℤ
  u k = g₁ (ι k) - g₂ (κ k)

  dist≡atoms : Pol.D2 p q m R S g₁ g₂ ≡ sumZ ℓ (λ k → u k * u k)
  dist≡atoms = R₁.cells-to-atoms m (λ i j → (g₁ i - g₂ j) * (g₁ i - g₂ j)) count

  ID≡atoms : ID₁ - ID₂ ≡ sumZ ℓ (λ k → u k * δ k)
  ID≡atoms = PE.trans (PE.cong₂ _-_
      (PE.trans (sumZ-cong p λ i i<p → PE.cong (g₁ i *_) (add₁ i i<p)) (R₁.id-to-atoms g₁ δ))
      (PE.trans (sumZ-cong q λ j j<q → PE.cong (g₂ j *_) (add₂ j j<q)) (R₂.id-to-atoms g₂ δ)))
    (PE.trans (PE.sym (sumZ-sub ℓ (λ k → g₁ (ι k) * δ k) (λ k → g₂ (κ k) * δ k)))
      (sumZ-cong ℓ λ k _ → r (g₁ (ι k)) (g₂ (κ k)) (δ k)))
    where r : ∀ x y d → x * d - y * d ≡ (x - y) * d
          r = solve-∀

  -- the bound
  apartment-bound : Pol.D2 p q m R S g₁ g₂ ≤ᶻ N * (ID₁ - ID₂) →
                    Pol.D2 p q m R S g₁ g₂ ≤ᶻ (N * N) * sumZ ℓ (λ k → δ k * δ k)
  apartment-bound stab = PE.subst₂ _≤ᶻ_ (PE.sym dist≡atoms) PE.refl
    (ratio-bound ℓ u δ N (PE.subst₂ _≤ᶻ_ dist≡atoms (PE.cong (N *_) ID≡atoms) stab))
