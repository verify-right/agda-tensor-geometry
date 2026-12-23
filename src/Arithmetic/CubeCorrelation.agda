{-# OPTIONS --safe --without-K #-}
-- Kleitman's and the weighted Harris inequality for down-sets of the
-- Boolean cube, as instances of `Arithmetic.CubeWeighted.harris` (HK-1, HK-2).
--
--   HK-1   |P|·|Q| ≤ 2ⁿ·|P ∩ Q|                          (unit weights)
--   HK-2   Z_P(σ)·Z_Q(σ) ≤ Z_{P∩Q}(σ)·Π(1+σᵢ)           (σ ≥ 0)
-- with Z_P(σ) = Σ_{U∈P} Π_{i∈U} σᵢ the partition function of P.
module Arithmetic.CubeCorrelation where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc)
open import Data.Vec.Base using (Vec; []; _∷_; map; replicate)
open import Data.Product.Base using (_×_; _,_)
open import Data.Unit.Base using (⊤; tt)
open import Data.Rational.Base as Q using (ℚ; 0ℚ; 1ℚ; _+_; _*_; _≤_)
import Data.Rational.Properties as QP
open import Data.Rational.Tactic.RingSolver using (solve-∀)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst₂)
open import Arithmetic.CubeBasics using (Cube)
open import Arithmetic.CubeWalsh using (pow2)
open import Arithmetic.CubeWeighted

------------------------------------------------------------------------
-- HK-1: unit weights

ones : ∀ n → Wt n
ones n = replicate n (1ℚ , 1ℚ)

ones-nn : ∀ n → NN (ones n)
ones-nn zero    = tt
ones-nn (suc n) = (0≤1 , 0≤1) , ones-nn n

-- Number of members of P.
count : ∀ {n} → Pred n → ℚ
count P = WS P (ones _)

count-⊤ : ∀ n → count (⊤ᵖ {n}) ≡ pow2 n
count-⊤ zero    = refl
count-⊤ (suc n) = trans (WS-step ⊤ᵖ 1ℚ 1ℚ (ones n)) (trans (cong₂ _+_ (cong (1ℚ *_) (count-⊤ n)) (cong (1ℚ *_) (count-⊤ n))) (ring (pow2 n)))
  where ring : ∀ p → 1ℚ * p + 1ℚ * p ≡ (1ℚ + 1ℚ) * p
        ring = solve-∀

-- Kleitman: down-sets of {0,1}ⁿ are positively correlated.
kleitman : ∀ {n} (P Q : Pred n) → DownClosed P → DownClosed Q →
  count P * count Q ≤ count (P ∧ᵖ Q) * pow2 n
kleitman {n} P Q dp dq = subst₂ _≤_ refl (cong (count (P ∧ᵖ Q) *_) (count-⊤ n)) (harris (ones n) (ones-nn n) P Q dp dq)

------------------------------------------------------------------------
-- HK-2: partition functions

-- Weights (1, σᵢ).
ωσ : ∀ {n} → Vec ℚ n → Wt n
ωσ = map (λ s → (1ℚ , s))

NNσ : ∀ {n} → Vec ℚ n → Set
NNσ []       = ⊤
NNσ (s ∷ σ) = 0ℚ ≤ s × NNσ σ

ωσ-nn : ∀ {n} (σ : Vec ℚ n) → NNσ σ → NN (ωσ σ)
ωσ-nn []       _        = tt
ωσ-nn (s ∷ σ) (0≤s , p) = (0≤1 , 0≤s) , ωσ-nn σ p

-- Z_P(σ) = Σ_{U∈P} Π_{i∈U} σᵢ
Z : ∀ {n} → Pred n → Vec ℚ n → ℚ
Z P σ = WS P (ωσ σ)

-- Π(1+σᵢ)
Πσ : ∀ {n} → Vec ℚ n → ℚ
Πσ []       = 1ℚ
Πσ (s ∷ σ) = (1ℚ + s) * Πσ σ

Z-⊤ : ∀ {n} (σ : Vec ℚ n) → Z ⊤ᵖ σ ≡ Πσ σ
Z-⊤ []       = refl
Z-⊤ (s ∷ σ) = trans (WS-step ⊤ᵖ 1ℚ s (ωσ σ)) (trans (cong₂ _+_ (cong (1ℚ *_) (Z-⊤ σ)) (cong (s *_) (Z-⊤ σ))) (ring s (Πσ σ)))
  where ring : ∀ s p → 1ℚ * p + s * p ≡ (1ℚ + s) * p
        ring = solve-∀

-- Weighted Harris–Kleitman.
harris-Z : ∀ {n} (σ : Vec ℚ n) → NNσ σ → (P Q : Pred n) → DownClosed P → DownClosed Q →
  Z P σ * Z Q σ ≤ Z (P ∧ᵖ Q) σ * Πσ σ
harris-Z σ nn P Q dp dq = subst₂ _≤_ refl (cong (Z (P ∧ᵖ Q) σ *_) (Z-⊤ σ)) (harris (ωσ σ) (ωσ-nn σ nn) P Q dp dq)
