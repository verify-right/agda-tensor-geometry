{-# OPTIONS --safe --without-K #-}
-- Additive price of a leading degeneration.
--
-- Powers.restrict realises the kth power of the target as a restriction of
-- (1 + k·h)^(m − 1) copies of the kth power of the source. For every
-- positive k whose target power is not the zero tensor, the restriction
-- law bounds that price by the price of the copies. The shared copy charge
-- adds L(B(m − 1, k·h)): L n charges for n + 1 labels, and
-- 1 + B(m − 1, k·h) = (1 + k·h)^(m − 1). Power scaling replaces the price
-- of each positive power by that many copies of the original price.
-- PolynomialCharge.from-positive then removes the label charge. The
-- nonzero witnesses are arguments.
--
-- Prices take values in an ordered commutative monoid. No normalized price
-- and no sum law are used.
--
-- Eto, Theorem 3.5(a).
-- https://hexagonmath.org/pdf/2612.04265v1#page=10
open import Algebra.Bundles using (CommutativeMonoid; CommutativeSemiring)
import Tensor.Coefficients
module Arithmetic.PreflatDegeneration {c e o} (M : CommutativeMonoid c e)
  (let open CommutativeMonoid M)
  (_≤_ : Carrier → Carrier → Set o)
  (≤-reflexive : ∀ {x y} → x ≈ y → x ≤ y)
  (≤-trans : ∀ {x y z} → x ≤ y → y ≤ z → x ≤ z)
  (∙-mono : ∀ {x y u v} → x ≤ y → u ≤ v → (x ∙ u) ≤ (y ∙ v))
  {r ℓ} (K P : CommutativeSemiring r ℓ)
  (L : Tensor.Coefficients.Laws K P)
  (one : let open CommutativeSemiring K renaming (1# to oneK)
             open CommutativeSemiring P renaming (_≈_ to _≈ₚ_)
             open Tensor.Coefficients.Laws L using (C)
         in C oneK ≈ₚ CommutativeSemiring.1# P)
  (mul : let open CommutativeSemiring K renaming (_*_ to _*ₖ_)
             open CommutativeSemiring P renaming (_≈_ to _≈ₚ_; _*_ to _*ₚ_)
             open Tensor.Coefficients.Laws L using (C)
         in ∀ a b → C (a *ₖ b) ≈ₚ (C a *ₚ C b))
  where

open import Data.List.Base using (_∷_; length; map)
open import Data.List.Properties using (length-map)
open import Data.Nat.Base using (ℕ; suc; _*_; _^_)
open import Relation.Binary.PropositionalEquality using (_≡_) renaming (subst to ≡-subst)
open import Relation.Nullary using (¬_)
open import Algebra.Properties.CommutativeMonoid.Mult M using (_×_)
open Tensor.Coefficients.Laws L using (C)
open Tensor.Coefficients.Leading K P L using (Lead)
open import Tensor.Finite K using (Tensor)
import Tensor.Finite P as F
open import Tensor.Restriction K using (Restricts)
open import Tensor.Zero K using (IsZero)
open import Tensor.Legwise using (module Ops)
open Ops K using (power)
open import Arithmetic.CopyRestriction K using (⟨_⟩⊗_)
open import Arithmetic.LabelPower using (B)
open import Arithmetic.LinearOverhead M _≤_ ≤-reflexive ≤-trans ∙-mono
  using (Archimedean; Grouping)
open import Arithmetic.MapDegeneration K P L using (module Powers)
import Arithmetic.PolynomialCharge M _≤_ ≤-reflexive ≤-trans ∙-mono as PC

module Prices
  (arch : Archimedean)
  (charge : ℕ → Carrier)
  (group : Grouping charge)
  (floor : ε ≤ charge 0)
  (price : ∀ {ds} → Tensor ds → Carrier)
  (kept : ∀ {ds es} {S : Tensor ds} {T : Tensor es} →
     Restricts S T → ¬ IsZero T → price T ≤ price S)
  (lower : ∀ {ds} (T : Tensor ds) k → ¬ IsZero (power T (suc k)) →
     (suc k × price T) ≤ price (power T (suc k)))
  (upper : ∀ {ds} (T : Tensor ds) k →
     price (power T (suc k)) ≤ (suc k × price T))
  (shared : ∀ {e es} (T : Tensor (e ∷ es)) n →
     price (⟨ (suc n) ^ length es ⟩⊗ T) ≤ (price T ∙ charge (B (length es) n)))
  where

  -- k ≥ 1. The witness alive k says that the kth positive power is not zero.
  monotone : ∀ {d e ds es h}
    (A : F.Maps (e ∷ es) (d ∷ ds))
    (T : Tensor (d ∷ ds)) (U : Tensor (e ∷ es)) →
    (∀ x → Lead h (F.act A (λ i → C (T i)) x) (U x)) →
    (alive : ∀ k → ¬ IsZero (power U (suc k))) →
    price U ≤ price T
  monotone {ds = ds} {h = h} A T U lead alive =
    from-positive floor arch h (price U) (price T) step
    where
    open PC.At charge group (length ds)
    step : ∀ k →
      (suc k × price U) ≤ ((suc k × price T) ∙ charge (B (length ds) (suc k * h)))
    step k = ≤-trans (lower U k (alive k))
      (≤-trans (kept (route k) (alive k))
      (≤-trans (carried k) (∙-mono (upper T k) (≤-reflexive refl))))
      where
      route : ∀ k → Restricts (⟨ (suc (suc k * h)) ^ length ds ⟩⊗ power T (suc k))
                                 (power U (suc k))
      route k = Powers.restrict one mul A T U lead (suc k)
      carried : ∀ k →
        price (⟨ (suc (suc k * h)) ^ length ds ⟩⊗ power T (suc k)) ≤
        (price (power T (suc k)) ∙ charge (B (length ds) (suc k * h)))
      carried k = ≡-subst
        (λ s → price (⟨ (suc (suc k * h)) ^ s ⟩⊗ power T (suc k)) ≤
               (price (power T (suc k)) ∙ charge (B s (suc k * h))))
        (length-map (_^ suc k) ds)
        (shared (power T (suc k)) (suc k * h))
