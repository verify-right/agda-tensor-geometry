{-# OPTIONS --safe --without-K #-}
-- Absorbing a fixed overhead into a rate gap: if 0 < h < k and m ≥ D·h then
-- D·h^m ≤ k^m.  The proof is a Bernoulli inequality for (h+1)^m:
--   h^m·(h+m) ≤ h·(h+1)^m.
-- A catalyst bound D fixed before the block length m is absorbed by the strict
-- base gap h < k once m ≥ D·h.
module Arithmetic.FixedOverheadAbsorption where

open import Data.Nat.Base
open import Data.Nat.Properties
open import Data.Nat.Solver using (module +-*-Solver)
open +-*-Solver
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong; sym; trans)
open ≤-Reasoning

private
  step : ∀ h m P S → P * (h + m) ≤ h * S →
    (h * P) * (h + suc m) ≤ h * (suc h * S)
  step h m P S ih = begin
    (h * P) * (h + suc m)
      ≤⟨ m≤m+n _ (m * P) ⟩
    (h * P) * (h + suc m) + m * P
      ≡⟨ solve 3 (λ h m P → (h :* P) :* (h :+ (con 1 :+ m)) :+ m :* P
                              := (con 1 :+ h) :* (P :* (h :+ m))) refl h m P ⟩
    suc h * (P * (h + m))
      ≤⟨ *-monoʳ-≤ (suc h) ih ⟩
    suc h * (h * S)
      ≡⟨ solve 2 (λ h S → (con 1 :+ h) :* (h :* S) := h :* ((con 1 :+ h) :* S)) refl h S ⟩
    h * (suc h * S) ∎

-- h^m (h+m) ≤ h (h+1)^m
bernoulli : ∀ h m → h ^ m * (h + m) ≤ h * (suc h) ^ m
bernoulli h zero = ≤-reflexive (trans (cong (1 *_) (+-identityʳ h))
  (trans (*-identityˡ h) (sym (*-identityʳ h))))
bernoulli h (suc m) = step h m (h ^ m) (suc h ^ m) (bernoulli h m)

-- (h+1)^m ≥ (D+1) h^m once m ≥ D h, for h ≥ 1.
absorb-suc : ∀ D h m → 1 ≤ h → D * h ≤ m → (suc D) * h ^ m ≤ (suc h) ^ m
absorb-suc D h@(suc h′) m 1≤h Dh≤m = *-cancelˡ-≤ h (begin
  h * (suc D * h ^ m)
    ≡⟨ solve 3 (λ h D P → h :* ((con 1 :+ D) :* P) := P :* (h :* (con 1 :+ D))) refl h D (h ^ m) ⟩
  h ^ m * (h * suc D)
    ≡⟨ cong (h ^ m *_) (trans (*-suc h D) (cong (h +_) (*-comm h D))) ⟩
  h ^ m * (h + D * h)
    ≤⟨ *-monoʳ-≤ (h ^ m) (+-monoʳ-≤ h Dh≤m) ⟩
  h ^ m * (h + m)
    ≤⟨ bernoulli h m ⟩
  h * suc h ^ m ∎)

-- D·h^m ≤ k^m for 0 < h < k and m ≥ D·h.
absorb : ∀ D h k m → 1 ≤ h → h < k → D * h ≤ m → D * h ^ m ≤ k ^ m
absorb D h k m 1≤h h<k Dh≤m = begin
  D * h ^ m       ≤⟨ *-monoˡ-≤ (h ^ m) (n≤1+n D) ⟩
  suc D * h ^ m   ≤⟨ absorb-suc D h m 1≤h Dh≤m ⟩
  suc h ^ m       ≤⟨ ^-monoˡ-≤ m h<k ⟩
  k ^ m ∎
