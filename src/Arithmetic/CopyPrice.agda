{-# OPTIONS --safe --without-K #-}
-- Eto, The Integers We Thought We Knew, Lemma A.3.
-- https://hexagonmath.org/pdf/2612.04265v1#page=43
-- Prices are measured in binary units. The l+1 paired sites form I,
-- the s spectator sites form J ∖ I, and the new site is z.
open import Algebra.Bundles using (CommutativeMonoid; CommutativeRing)
module Arithmetic.CopyPrice {c e o} (M : CommutativeMonoid c e)
  (let open CommutativeMonoid M)
  (_≤_ : Carrier → Carrier → Set o)
  (ref : ∀ {x y} → x ≈ y → x ≤ y)
  (chain : ∀ {x y z} → x ≤ y → y ≤ z → x ≤ z)
  (mono : ∀ {x y u v} → x ≤ y → u ≤ v → (x ∙ u) ≤ (y ∙ v)) where

open import Arithmetic.LinearOverhead M _≤_ ref chain mono
open import Algebra.Properties.CommutativeMonoid.Mult M using (_×_)
open import Data.Nat.Base using (ℕ; suc; _*_; _+_)
import Data.Nat.Properties as N
open import Data.List.Base using (_++_)
import Data.Rational.Properties as Q
import Arithmetic.CopyWitness as W
import Arithmetic.CopyWeights as Weights
import Arithmetic.CopyBounds as Bounds
private
  S = CommutativeRing.commutativeSemiring Q.+-*-commutativeRing
open import Tensor.Finite S using (Tensor; Index)
open import Tensor.Restriction S using (Restricts)
open import Tensor.Legwise using (module Ops)
open Ops S using (power)
open import Arithmetic.CrossingRoute S using (slices)
open import Arithmetic.CopyRestriction S using (⟨_⟩⊗_)

module Sites (l s : ℕ) where
  private
    module C (n : ℕ) = W n l s
    legs = λ n → C.ss n ++ Weights.active n l
    Slice = λ n → Index (C.ss n) → Tensor (Weights.active n l)
    join = λ n (T : Slice n) → slices (C.ss n) T
    D = suc l + suc l

  -- A charges a label on I ∪ {z}. B charges one on J ∪ {z}.
  -- The upper and lower bounds are the directions of multiplicativity
  -- actually used. A total price can assign the zero tensor the identity.
  module Prices (arch : Archimedean) (A B : ℕ → Carrier)
    (groupA : Grouping A) (groupB : Grouping B)
    (F : ∀ {ds} → Tensor ds → Carrier)
    (restriction : ∀ {ds es} {T : Tensor ds} {U : Tensor es} →
      Restricts T U → F U ≤ F T)
    (local-cost : ∀ n d (T : Slice n) →
      F (slices (C.ss n) (λ y → ⟨ suc d ⟩⊗ T y)) ≤ (F (join n T) ∙ A d))
    (global-cost : ∀ n k d (T : Tensor (legs n)) →
      F (⟨ suc d ⟩⊗ power T k) ≤ ((k × F T) ∙ B d))
    (power-bound : ∀ n k (T : Tensor (legs n)) → (k × F T) ≤ F (power T k))
    where

    private
      remove : ∀ n d (T U : Slice n) →
        (∀ k → Restricts (⟨ suc (k * d) ⟩⊗ power (join n T) k) (power (join n U) k)) →
        F (join n U) ≤ F (join n T)
      remove n d T U route = Cost.eliminate B groupB arch d (F (join n U)) (F (join n T))
        (λ k → chain (power-bound n k (join n U))
          (chain (restriction (route k)) (global-cost n k (k * d) (join n T))))

    -- Only the first restriction contributes a price after taking powers.
    finite : ∀ n → F (join n (C.Y n)) ≤ (F (join n (C.X n)) ∙ A (Bounds.width n l))
    finite n = chain (remove n (l * Bounds.cap n) (C.second-slice n) (C.Y n) (C.stage-three n))
      (chain (remove n (Bounds.cap n) (C.first-slice n) (C.second-slice n) (C.stage-two n))
        (chain (restriction (C.stage-one n)) (local-cost n (Bounds.width n l) (C.X n))))

    -- At q = 2^(1+i) the input has price at most (1+i) δ(J).
    -- The output carries independent labels on J ∪ {z} and I.
    -- These two endpoint bounds are the required instances of A.1.
    copying : ∀ δJz δI δJ →
      (∀ i → let n = bits (suc i) in F (join n (C.X n)) ≤ (suc i × δJ)) →
      (∀ i → let n = bits (suc i) in
        (suc i × (δJz ∙ δI)) ≤ F (join n (C.Y n))) →
      (δJz ∙ δI) ≤ (δJ ∙ A 1)
    copying δJz δI δJ input output = absorb arch A groupA D (δJz ∙ δI) δJ step
      where
      step : ∀ i → (suc i × (δJz ∙ δI)) ≤ ((suc i × δJ) ∙ A (D * bits (suc i)))
      step i rewrite N.*-distribʳ-+ (bits (suc i)) (suc l) (suc l) =
        chain (output i) (chain (finite (bits (suc i))) (mono (input i) (ref refl)))
