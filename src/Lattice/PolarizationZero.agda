{-# OPTIONS --safe --without-K #-}
-- A vanishing squared distance forces equal grades on every cell of positive multiplicity.
--
-- D2 = Σᵢⱼ mᵢⱼ (hᵢ − gⱼ)² is a sum of nonnegative terms (`Lattice.Polarization.D2-nonneg`);
-- if it is 0, every term is 0, so mᵢⱼ = 0 or hᵢ = gⱼ (`D2-zero`).
module Lattice.PolarizationZero where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc) renaming (_<_ to _<ₙ_)
open import Data.Nat.Properties using (m<n⇒m<1+n; n<1+n; <-cmp; <⇒≱; ≤-pred)
open import Data.Integer.Base using (ℤ; +_; _+_; _*_; _-_; 0ℤ; -[1+_]; +≤+) renaming (_≤_ to _≤ᶻ_)
open import Data.Integer.Properties using (≤-refl; ≤-trans; ≤-reflexive; ≤-antisym; +-mono-≤; +-monoʳ-≤; +-monoˡ-≤; *-monoˡ-≤-nonNeg; *-zeroʳ;
  +-identityʳ; +-identityˡ; i-j≡0⇒i≡j; i*j≡0⇒i≡0∨j≡0; +-injective; pos-*)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Empty using (⊥-elim)
open import Relation.Binary using (tri<; tri≈; tri>)
open import Relation.Binary.PropositionalEquality as PE using (_≡_)
open import Finite.SumZ
open import Finite.SumZOrder public using (sumZ-nonneg) renaming (sumZ-zero⇒ to sumZ-zero)
open import Lattice.Polarization using (D2)

square-nonneg : ∀ x → 0ℤ ≤ᶻ x * x
square-nonneg (+ n) = ≤-trans (+≤+ ℕ.z≤n) (≤-reflexive (pos-* n n))
square-nonneg -[1+ n ] = ≤-trans (+≤+ ℕ.z≤n) (≤-reflexive (pos-* (suc n) (suc n)))

nonneg-zero : ∀ a b → 0ℤ ≤ᶻ a → 0ℤ ≤ᶻ b → a + b ≡ 0ℤ → a ≡ 0ℤ × b ≡ 0ℤ
nonneg-zero a b 0≤a 0≤b e =
  ≤-antisym (≤-trans (≤-trans (≤-reflexive (PE.sym (+-identityʳ a))) (+-monoʳ-≤ a 0≤b)) (≤-reflexive e)) 0≤a ,
  ≤-antisym (≤-trans (≤-trans (≤-reflexive (PE.sym (+-identityˡ b))) (+-monoˡ-≤ b 0≤a)) (≤-reflexive e)) 0≤b

D2-zero : ∀ (p q : ℕ) (m : ℕ → ℕ → ℕ) (R S : ℕ → ℕ) (h g : ℕ → ℤ) → D2 p q m R S h g ≡ 0ℤ →
          ∀ i j → i <ₙ p → j <ₙ q → m i j ≡ 0 ⊎ h i ≡ g j
D2-zero p q m R S h g e i j i<p j<q = decide (sumZ-zero q _ (λ j _ → term-nn i j) rowzero j j<q)
  where
  term-nn : ∀ i j → 0ℤ ≤ᶻ + m i j * ((h i - g j) * (h i - g j))
  term-nn i j = ≤-trans (≤-reflexive (PE.sym (*-zeroʳ (+ m i j)))) (*-monoˡ-≤-nonNeg (+ m i j) (square-nonneg (h i - g j)))
  rowzero : sumZ q (λ j → + m i j * ((h i - g j) * (h i - g j))) ≡ 0ℤ
  rowzero = sumZ-zero p _ (λ i _ → sumZ-nonneg q _ (λ j _ → term-nn i j)) e i i<p
  decide : + m i j * ((h i - g j) * (h i - g j)) ≡ 0ℤ → m i j ≡ 0 ⊎ h i ≡ g j
  decide z with i*j≡0⇒i≡0∨j≡0 (+ m i j) z
  ... | inj₁ mz = inj₁ (+-injective mz)
  ... | inj₂ sz with i*j≡0⇒i≡0∨j≡0 (h i - g j) sz
  ...   | inj₁ d = inj₂ (i-j≡0⇒i≡j (h i) (g j) d)
  ...   | inj₂ d = inj₂ (i-j≡0⇒i≡j (h i) (g j) d)
