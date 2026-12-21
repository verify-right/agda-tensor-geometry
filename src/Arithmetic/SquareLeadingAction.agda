{-# OPTIONS --safe --without-K #-}
-- The leading-coefficient hypothesis for one square entry.
--
-- Fix output labels and a list polynomial that agrees with
-- SquareLeadingTerm.coefficient through degree 6n². Every lower
-- coefficient of that filtered sum is zero, and the coefficient at
-- 6n² is δ(v₁, v₂) · δ(u₁, u₂). The polynomial therefore satisfies
-- the Lead hypothesis of ListMapDegeneration.restrict at degree 6n².
-- Coefficients above 6n² are not constrained.
--
-- Off either paired wire, SquareOffDiagonal.action-off sends a scalar
-- multiple of the supply entry to zero. A polynomial whose degree-N
-- coefficient is that multiple, and whose lower coefficients vanish,
-- satisfies Lead N with value zero. SquareWireDelta.I-combine rewrites
-- a paired identity value into the product of the component identities.
-- The five-leg identity that would supply the agreement is not proved.
--
-- Eto, Theorem 7.8, the coefficient hypothesis before power restriction.
-- https://hexagonmath.org/pdf/2612.04265v1#page=33
open import Algebra.Bundles using (CommutativeRing)
module Arithmetic.SquareLeadingAction {c ℓ} (R : CommutativeRing c ℓ) where

open CommutativeRing R renaming (_*_ to _·_) hiding (zero)
open import Data.Fin.Base using (Fin; toℕ; combine)
open import Data.List.Base using (List; length)
open import Data.Nat.Base using (ℕ; _*_; _<_; _≤_)
open import Data.Nat.Properties using (≤-refl; <⇒≤)
open import Data.Product.Base using (_×_; _,_)
open import Data.Sum.Base using (_⊎_)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
open import Polynomial.ListRing R using (Poly; coeff; polyRing)
open import Polynomial.UnitNodeVanishing R using (Sep)
open import Arithmetic.ListMapDegeneration R using (laws)
open import Arithmetic.SquareWeights R using (Weight)
import Tensor.Coefficients as Coefficients
import Arithmetic.SquareLeadingTerm as Term

private
  RS = commutativeSemiring
  PS = CommutativeRing.commutativeSemiring polyRing

open Coefficients.Leading RS PS laws using (Lead)
open Term.Leading R using (δ)
open import Matrix.Base semiring using (Matrix; I)
open import Arithmetic.SquareOffDiagonal semiring using (action-off)
open import Arithmetic.SquareWireSupply semiring using (supply-entry)
open import Arithmetic.SquareWireDelta semiring using (I-combine)

-- One output entry. The agreement with the filtered sum is a hypothesis.
module Agree (as : List Carrier) (sep : Sep as) (n : ℕ)
             (centre : Fin (length as)) (centre≡ : toℕ centre ≡ 2 * n)
             (enough : 4 * n < length as) (w : Weight (ℕ × ℕ))
             (h v₁ v₂ k u₁ u₂ : ℕ)
             (h≤n : h ≤ n) (v₁≤n : v₁ ≤ n) (v₂≤n : v₂ ≤ n)
             (k≤n : k ≤ n) (u₁≤n : u₁ ≤ n) (u₂≤n : u₂ ≤ n)
             (p : Poly)
             (upto : ∀ e → e ≤ 6 * n * n → coeff p e ≈ Term.Leading.Coefficients.coefficient
               R as sep n centre centre≡ enough w h v₁ v₂ k u₁ u₂
               h≤n v₁≤n v₂≤n k≤n u₁≤n u₂≤n e) where

  open module C = Term.Leading.Coefficients R as sep n centre centre≡ enough w
    h v₁ v₂ k u₁ u₂ h≤n v₁≤n v₂≤n k≤n u₁≤n u₂≤n
    using (below-vanishes; leading)

  cutoff : ℕ
  cutoff = 6 * n * n

  matched : Lead cutoff p (δ v₁ v₂ · δ u₁ u₂)
  matched = lower , top
    where
    lower : ∀ i → i < cutoff → coeff p i ≈ 0#
    lower i i< = trans (upto i (<⇒≤ i<)) (below-vanishes i i<)
    top : coeff p cutoff ≈ δ v₁ v₂ · δ u₁ u₂
    top = trans (upto cutoff ≤-refl) leading

-- A mismatched wire label makes the leading value zero.
off : ∀ {q L N} (C : Matrix q q) {h h′ k k′ : Fin q}
      (ℓ ℓ′ m m′ ℓ₀ m₀ : Fin L) (miss : h ≢ h′ ⊎ k ≢ k′)
      (p : Poly) (γ : Carrier) →
      (∀ i → i < N → coeff p i ≈ 0#) →
      coeff p N ≈ γ · supply-entry C h h′ k k′ ℓ ℓ′ m m′ ℓ₀ m₀ →
      Lead N p 0#
off C ℓ ℓ′ m m′ ℓ₀ m₀ miss p γ lower top =
  lower , trans top (action-off C ℓ ℓ′ m m′ ℓ₀ m₀ miss γ)

-- A paired identity is the product of the component identities.
factor : ∀ {h q} {p : Poly} (a c a′ c′ b d b′ d′ : Fin q) →
  Lead h p (I (combine a a′) (combine c c′) · I (combine b b′) (combine d d′)) →
  Lead h p ((I a c · I a′ c′) · (I b d · I b′ d′))
factor a c a′ c′ b d b′ d′ (lower , top) =
  lower , trans top (*-cong (I-combine a c a′ c′) (I-combine b d b′ d′))
