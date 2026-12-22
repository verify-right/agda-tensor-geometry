{-# OPTIONS --safe --without-K #-}
-- Polynomial degeneration, arbitrary source. Compare Bini, Proposition 4.1
-- https://doi.org/10.1007/BF02575865 and Tensor.Amplification.exact-power.
-- Keeping the degree h fixed gives a polynomial budget in the power k.
open import Algebra.Bundles using (CommutativeSemiring)
import Tensor.Coefficients
module Arithmetic.MapDegeneration {c ℓ} (R P : CommutativeSemiring c ℓ)
  (L : Tensor.Coefficients.Laws R P) where

open CommutativeSemiring R hiding (zero)
private module S = CommutativeSemiring P
open Tensor.Coefficients.Laws L
open Tensor.Coefficients.Leading R P L using (Lead; times; change)
open import Tensor.Finite R using (Tensor; Index; Shape)
import Tensor.Finite P as F
open import Tensor.Legwise using (module Ops; power-step; unpair)
open Ops R using (power)
private module B = Ops P
open import Tensor.Restriction R using (Restricts; restricts-congʳ)
open import Arithmetic.MapCoefficient R P L using (extract-with)
open import Arithmetic.RestrictionPower P using (power-maps; act-power)
open import Arithmetic.CopyRestriction R using (⟨_⟩⊗_)
open import Tensor.Amplification R P L using (overhead)
open import Tensor.Extraction R P L using (slots)
open import Data.Nat.Base using (ℕ; suc; zero; _^_; _≤_) renaming (_*_ to _*ₙ_)
open import Data.List.Base using (length; _∷_; map)
open import Data.List.Properties using (length-map)
open import Data.Product.Base using (_,_; proj₁; proj₂)
import Relation.Binary.PropositionalEquality as E

leading-power : ∀ {es h} (V : F.Tensor es) (U : Tensor es) →
  (∀ i → Lead h (V i) (U i)) → ∀ k x → Lead (k *ₙ h) (B.power V k x) (power U k x)
leading-power V U lead zero x = (λ i ()) , unit
leading-power {es} V U lead (suc k) x =
  times (lead (proj₁ p)) (leading-power V U lead k (proj₂ p))
  where p = unpair (power-step es k) x

module Powers (one : C 1# S.≈ S.1#) (mul : ∀ a b → C (a * b) S.≈ (C a S.* C b)) where
  private
    constants : ∀ {ds} (T : Tensor ds) k x →
      C (power T k x) S.≈ B.power (λ i → C (T i)) k x
    constants T zero x = one
    constants {ds} T (suc k) x = S.trans (mul (T (proj₁ p)) (power T k (proj₂ p)))
      (S.*-cong S.refl (constants T k (proj₂ p)))
      where p = unpair (power-step ds k) x

  restrict-with : ∀ {d ds es h} (As : F.Maps es (d ∷ ds)) (T : Tensor (d ∷ ds)) (U : Tensor es) →
    (∀ x → Lead h (F.act As (λ i → C (T i)) x) (U x)) → ∀ k budget →
    slots (length ds) (k *ₙ h) ≤ budget →
    Restricts (⟨ budget ⟩⊗ power T k) (power U k)
  restrict-with {ds = ds} {h = h} As T U lead k budget le =
    restricts-congʳ (λ x → proj₂ (change (equality x) refl
      (leading-power (F.act As lifted) U lead k x)))
      (extract-with (k *ₙ h) (power-maps As k) (power T k) budget
        (E.subst (λ t → slots t (k *ₙ h) ≤ budget) (E.sym (length-map (_^ k) ds)) le))
    where
    lifted : F.Tensor _
    lifted i = C (T i)
    equality : ∀ x → F.act (power-maps As k) (λ i → C (power T k i)) x S.≈
      B.power (F.act As lifted) k x
    equality x = S.trans (F.act-cong {As = power-maps As k} F.≋ᵐ-refl (constants T k) x)
      (act-power As lifted k x)

  restrict : ∀ {d ds es h} (As : F.Maps es (d ∷ ds)) (T : Tensor (d ∷ ds)) (U : Tensor es) →
    (∀ x → Lead h (F.act As (λ i → C (T i)) x) (U x)) → ∀ k →
    Restricts (⟨ suc (k *ₙ h) ^ length ds ⟩⊗ power T k) (power U k)
  restrict {ds = ds} {h = h} As T U lead k =
    restrict-with As T U lead k (suc (k *ₙ h) ^ length ds) (overhead (length ds) (k *ₙ h))
