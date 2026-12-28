{-# OPTIONS --safe --without-K #-}
-- Formula (6.2) over ℤ_(p): p does not divide D_j exactly when T_w = Σ_e w_e a_e ⊗ ε_e ⊗ b_e restricts to the unit
-- diagonal Δ_j over ℤ_(p). Here D_j is the content of `Arithmetic.PairedContentFormula`, A, B are integer matrices
-- and p = q + 2.
--
--   `content-restricts`   p ∤ D_j → T_w ≥ Δ_j
--   `restricts-content`   T_w ≥ Δ_j → p ∤ D_j
--
-- Source: M. Tomov, Arithmetic tensor geometry and algebraic topology, Theorem 6.1,
-- https://hexagonmath.org/pdf/2612.06018v1 . The restriction criterion is `Tensor.PairedRestriction`.
open import Data.Nat.Base using (ℕ; suc)
open import Data.Nat.Primality using (Prime)
module Arithmetic.PairedContentLocal (q : ℕ) (pp : Prime (suc (suc q))) where

open import Data.Fin.Base using (Fin)
open import Data.Integer.Base as ℤ using (ℤ; +_; -[1+_]; ∣_∣)
open import Data.Product.Base using (Σ-syntax; _,_)
open import Data.Sum.Base using (inj₁; inj₂)
open import Data.Empty using (⊥-elim)
open import Relation.Nullary using (Dec; yes; no; ¬_)
open import Relation.Binary.PropositionalEquality using (cong)
open import Algebra.Bundles using (CommutativeRing)
import Data.Integer.Properties as Z
open import Matrix.Base (CommutativeRing.semiring Z.+-*-commutativeRing) using (Matrix)
open import Arithmetic.RationalInclusion using (ι; ι-+; ι-*; ι-neg)
open import Arithmetic.LocalInteger using (ℤ₍ₚ₎; fromℤ)
open import Arithmetic.LocalValuation q pp using (classify; uniformizer-nonunit)
open import Tensor.LocalSubrank using (unitℤ)

private
  p : ℕ
  p = suc (suc q)

  R = ℤ₍ₚ₎ p pp
  module R = CommutativeRing R
  φ = fromℤ p pp

open import Arithmetic.PairedContent R using () renaming (_∣_ to _∣R_)
open import Algebra.Morphism.Structures using (IsRingHomomorphism)

private
  abstract
    hom : IsRingHomomorphism (CommutativeRing.rawRing Z.+-*-commutativeRing) R.rawRing φ
    hom = record
      { isSemiringHomomorphism = record
        { isNearSemiringHomomorphism = record
          { +-isMonoidHomomorphism = record
            { isMagmaHomomorphism = record
              { isRelHomomorphism = record { cong = cong ι } ; homo = ι-+ }
            ; ε-homo = R.refl {R.0#} }
          ; *-homo = ι-* }
        ; 1#-homo = R.refl {R.1#} }
      ; -‿homo = ι-neg }

import Arithmetic.PairedContentRestriction R φ hom as Generic

private
  π : R.Carrier
  π = φ (+ p)

  nonunit : ¬ (π ∣R R.1#)
  nonunit (x , e) = uniformizer-nonunit x e

  divisible? : ∀ x → Dec (π ∣R x)
  divisible? x with classify 0 x
  ... | inj₂ (z , e) = yes (Generic.divides-multiple π x z e)
  ... | inj₁ (ℕ.zero , u , u′ , _ , uu′ , e) = no (Generic.unit-undivided π x u u′ uu′ e nonunit)

module _ {dA dB k : ℕ} (A : Matrix dA k) (B : Matrix dB k) (w : Fin k → ℤ) (j : ℕ) where

  content-restricts = Generic.content-restricts p pp (unitℤ p pp) divisible? nonunit A B w j

  restricts-content = Generic.restricts-content p pp (unitℤ p pp) divisible? nonunit A B w j
