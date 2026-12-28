{-# OPTIONS --safe --without-K #-}
-- Formula (6.2) over a commutative ring R with a ring homomorphism φ : ℤ → R: p does not divide D_j exactly when
-- T_w = Σ_e w_e a_e ⊗ ε_e ⊗ b_e restricts to the unit diagonal Δ_j over R. Here D_j is the content of
-- `Arithmetic.PairedContentFormula` and A, B are integer matrices. R must satisfy: integers prime to p are units,
-- divisibility by φ p is decidable and φ p does not divide 1.
--
--   `content-restricts`   p ∤ D_j → T_w ≥ Δ_j
--   `restricts-content`   T_w ≥ Δ_j → p ∤ D_j
--
-- Instances: `Arithmetic.PairedContentModular` (ℤ/p^h) and `Arithmetic.PairedContentLocal` (ℤ_(p)).
-- Source: M. Tomov, Arithmetic tensor geometry and algebraic topology, Theorem 6.1,
-- https://hexagonmath.org/pdf/2612.06018v1 . The restriction criterion is `Tensor.PairedRestriction`.
open import Algebra.Bundles using (CommutativeRing)
open import Data.Integer.Base using (ℤ)
open import Algebra.Morphism.Structures using (IsRingHomomorphism)
import Data.Integer.Properties as Z
module Arithmetic.PairedContentRestriction {c ℓ} (R : CommutativeRing c ℓ) (φ : ℤ → CommutativeRing.Carrier R)
  (φ-hom : IsRingHomomorphism (CommutativeRing.rawRing Z.+-*-commutativeRing) (CommutativeRing.rawRing R) φ) where

open CommutativeRing R using (Carrier; _≈_; _*_; 1#; commutativeSemiring; sym; trans; *-assoc; *-identityˡ; *-identityʳ; *-congʳ)
open import Data.Nat.Base using (ℕ)
import Data.Nat.Divisibility as ND
open import Data.Nat.Primality using (Prime)
open import Data.Fin.Base using (Fin)
open import Data.Integer.Base using (+_; ∣_∣)
open import Data.Product.Base using (Σ-syntax; _,_)
open import Relation.Nullary using (Dec; ¬_)
open import Matrix.Base (CommutativeRing.semiring Z.+-*-commutativeRing) using (Matrix)
open import Arithmetic.PairedContentFormula using (module Content)
open import Arithmetic.PairedContent R using (_∣_)
open import Tensor.Restriction commutativeSemiring using (Restricts)
import Tensor.WeightedDiagonal R as WD
open import Tensor.PairedRestriction R φ φ-hom using (module Pencil)

-- Divisibility tests for a ring with a factorisation x = π^k · unit.
divides-multiple : ∀ π x z → x ≈ (π * 1#) * z → π ∣ x
divides-multiple π x z e = z , trans (*-congʳ (sym (*-identityʳ π))) (sym e)

unit-undivided : ∀ π x u u′ → u * u′ ≈ 1# → x ≈ 1# * u → ¬ (π ∣ 1#) → ¬ (π ∣ x)
unit-undivided π x u u′ uu′ e nonunit (y , d) =
  nonunit (y * u′ , trans (sym (*-assoc π y u′)) (trans (*-congʳ (trans d (trans e (*-identityˡ u)))) uu′))

module _ (p : ℕ) (pp : Prime p)
  (units : ∀ z → ¬ (p ND.∣ ∣ z ∣) → Σ[ u ∈ Carrier ] u * φ z ≈ 1#)
  (divisible? : ∀ x → Dec (φ (+ p) ∣ x))
  (nonunit : ¬ (φ (+ p) ∣ 1#))
  {dA dB k : ℕ} (A : Matrix dA k) (B : Matrix dB k) (w : Fin k → ℤ) (j : ℕ) where

  open Content A B w j using (content; content-term; content-witness)
  open Pencil {j = j} A B w p using (restriction; selection)

  private
    T = WD.Tw (λ i e → φ (A i e)) (λ i e → φ (B i e)) (λ e → φ (w e))
    Δ = WD.Δ₃ {j} 1#

  content-restricts : ¬ (p ND.∣ content) → Restricts T Δ
  content-restricts nd = let I , J , K , _ , good = content-witness p nd
                         in restriction units I J K good

  restricts-content : Restricts T Δ → ¬ (p ND.∣ content)
  restricts-content r d = let I , J , K , inc , good = selection pp divisible? nonunit r
                          in good (ND.∣-trans d (content-term I J K inc))
