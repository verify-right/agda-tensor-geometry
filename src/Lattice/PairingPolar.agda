{-# OPTIONS --safe --without-K #-}
-- Polarization for the pairing of `Lattice.PairingMonotone`.
--
-- `Lattice.Polarization` proves D2 = ‖f‖² + ‖g‖² − 2·pair for a ℕ-table m of joint multiplicities with marginals R, S,
-- where pair = Σ mᵢⱼ hᵢ gⱼ. If m is the joint grade of a table r (`PairingMonotone.w r i j = m i j` in the box), the two pairings
-- agree (`pair-agree`) and D2 is `PairingMonotone.D₂` of the two norms and the pairing of r (`D2-is-D₂`). Hence D2 falls and
-- the opposition defect rises when the pairing rises along a specialization (`PairingMonotone.D₂-antitone`).
module Lattice.PairingPolar where

open import Data.Nat.Base using (ℕ; zero; suc) renaming (_<_ to _<ₙ_)
open import Data.Integer.Base using (ℤ; +_; _+_; _*_; _-_)
open import Data.Integer.Tactic.RingSolver using (solve-∀)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂)
open import Finite.SumZ using (sumZ)
open import Lattice.PairingMonotone using (Σ<; w; pair; D₂)
import Lattice.Polarization as Pol
open import Lattice.JointGrade using (sumN)

private
  Σ<≡sumZ : ∀ n f → Σ< n f ≡ sumZ n f
  Σ<≡sumZ zero f = refl
  Σ<≡sumZ (suc n) f = cong (_+ f n) (Σ<≡sumZ n f)

  Σ<-cong< : ∀ n {f g : ℕ → ℤ} → (∀ i → i <ₙ n → f i ≡ g i) → Σ< n f ≡ Σ< n g
  Σ<-cong< zero e = refl
  Σ<-cong< (suc n) e = cong₂ _+_ (Σ<-cong< n (λ i lt → e i (Data.Nat.Properties.<-trans lt (Data.Nat.Properties.n<1+n n)))) (e n (Data.Nat.Properties.n<1+n n))
    where import Data.Nat.Properties

module _ (p q : ℕ) (m : ℕ → ℕ → ℕ) (R S : ℕ → ℕ) (h g : ℕ → ℤ) (r : ℕ → ℕ → ℤ)
  (wm : ∀ i j → i <ₙ p → j <ₙ q → w r i j ≡ + m i j) where

  private
    f : ℕ → ℕ → ℤ
    f i j = + m i j * h i * g j
    ring : ∀ a b c → a * b * c ≡ (b * c) * a
    ring = solve-∀

  pair-agree : Pol.pair p q m R S h g ≡ pair p q h g r
  pair-agree = trans (sym step1) step2
    where
    step1 : Σ< p (λ i → Σ< q (f i)) ≡ Pol.pair p q m R S h g
    step1 = trans (Σ<-cong< p (λ i _ → Σ<≡sumZ q (f i))) (Σ<≡sumZ p _)
    step2 : Σ< p (λ i → Σ< q (f i)) ≡ pair p q h g r
    step2 = Σ<-cong< p (λ i lt → Σ<-cong< q (λ j lt′ → trans (ring (+ m i j) (h i) (g j)) (cong ((h i * g j) *_) (sym (wm i j lt lt′)))))

  -- D2 = D₂ of the two norms and the pairing of the table.
  module _ (rowM : ∀ i → i <ₙ p → sumN q (m i) ≡ R i) (colM : ∀ j → j <ₙ q → sumN p (λ i → m i j) ≡ S j) where
    D2-is-D₂ : Pol.D2 p q m R S h g ≡ D₂ (Pol.norm²ʳ p q m R S h g) (Pol.norm²ᶜ p q m R S h g) (pair p q h g r)
    D2-is-D₂ = trans (Pol.polarization p q m R S h g rowM colM)
      (cong (λ P → Pol.norm²ʳ p q m R S h g + Pol.norm²ᶜ p q m R S h g - (+ 2) * P) pair-agree)
