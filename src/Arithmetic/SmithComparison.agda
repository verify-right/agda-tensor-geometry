{-# OPTIONS --safe --without-K #-}
-- A finite rank-normalized version of Eto, Proposition 5.5.
-- https://hexagonmath.org/pdf/2612.04265v1#page=22
module Arithmetic.SmithComparison where

open import Data.Nat.Base using (ℕ; _*_; _^_; _∸_; _≤_)
import Data.Nat.Properties as N
open import Data.Nat.Divisibility using (∣⇒≤)
open import Data.Integer.Base using (∣_∣)
import Data.Integer.Properties as Z
open import Data.List.Relation.Unary.All using (All)
open import Data.List.Relation.Unary.Unique.Propositional using (Unique)
open import Data.Product.Base using (_,_)
open import Relation.Binary.PropositionalEquality using (subst)
open import Algebra.Bundles using (CommutativeRing)
private
  R = Z.+-*-commutativeRing
  S = CommutativeRing.commutativeSemiring R
open import Matrix.Base (CommutativeRing.semiring R) using (Matrix)
open import Matrix.Kronecker S using (power)
open import Matrix.KroneckerDeterminantPower R using (exponent)
open import Matrix.MinorSelection R using (rows; columns)
open import Matrix.Frobenius S using (energy)
open import Integer.Smith using (Result)
open import Arithmetic.SmithMinor using (module Certificate)
import Arithmetic.SmithAMGM as AM
open import Arithmetic.MinorPrimePower using (Approximant; approximant-budget)
open import Arithmetic.SmithPowerBudget using (power-budget)
open import Arithmetic.PrimeBudget using (Primes; budget)
open import Arithmetic.MatrixIndex using (smith-order)
open import Group.ExactIndex using (positive)

private
  raise : ∀ a d b k → (a * (d * d)) ^ k ≤ b →
    a ^ k * (d ^ k * d ^ k) ≤ b
  raise a d b k h = subst (λ u → a ^ k * u ≤ b) (N.^-distribʳ-* k d d)
    (subst (_≤ b) (N.^-distribʳ-* k a (d * d)) h)

module _ {m n} {X : Matrix m n} (s : Result X) where
  open Certificate s using (r; d)

  index-energy : r ^ r * (d * d) ≤ ∣ energy X ∣ ^ r
  index-energy with Certificate.nonzero s
  ... | i , j , ne = AM.Smith.Selected.index-amgm s i j
    (rows (λ a b → X a (j b)) i ne) (columns (λ a b → X (i a) b) j ne) ne

  comparison : ∀ {qs} (e ρ : ℕ → ℕ) → Primes qs → Unique qs →
    All (λ q → Approximant s q (e q) (ρ q)) qs →
    let b = budget (λ q → e q * (r ∸ ρ q)) qs
    in r ^ r * (b * b) ≤ ∣ energy X ∣ ^ r
  comparison e ρ ps us hs = N.≤-trans
    (N.*-monoʳ-≤ (r ^ r) (N.*-mono-≤ le le)) index-energy
    where
    le = ∣⇒≤ {{positive (smith-order s)}} (approximant-budget s e ρ ps us hs)

  -- sk indexes the supplied approximants. Only the base matrix enters the upper bound.
  power-comparison : ∀ k (sk : Result (power k X)) {qs} (e ρ : ℕ → ℕ) →
    Primes qs → Unique qs → All (λ q → Approximant sk q (e q) (ρ q)) qs →
    let b = budget (λ q → e q * (r ^ k ∸ ρ q)) qs
        t = exponent r k
    in (r ^ r) ^ t * (b * b) ≤ (∣ energy X ∣ ^ r) ^ t
  power-comparison k sk e ρ ps us hs = N.≤-trans
    (N.*-monoʳ-≤ ((r ^ r) ^ t) (N.*-mono-≤ le le))
    (raise (r ^ r) d _ t (N.^-monoˡ-≤ t index-energy))
    where
    t = exponent r k
    le = ∣⇒≤ {{N.m^n≢0 d t {{positive (smith-order s)}}}} (power-budget s k sk e ρ ps us hs)

-- A concrete selection also certifies that r^k is a valid minor order
-- of the power, independently of the compression argument.
open import Data.Fin.Base using (Fin)
open import Data.Nat.Base using (zero; suc)
open import Data.Integer.Base using (+_; ≢-nonZero)
import Data.Nat.Base as Nat
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong)
open import Matrix.KroneckerMinor R using (_⊠_; minor-⊗)
open import Matrix.Kronecker S using (⊗-cong)
open import Matrix.Determinant R using (det; det-cong)
open import Matrix.KroneckerDeterminantPower R using (det-power)
import Matrix.DivisibilityBudget R as Ring

private
  pick : ∀ {r m} k → (Fin r → Fin m) → Fin (r ^ k) → Fin (m ^ k)
  pick zero i a = a
  pick (suc k) i = i ⊠ pick k i

  select-power : ∀ {r m n} k (X : Matrix m n) (i : Fin r → Fin m) (j : Fin r → Fin n) a b →
    power k X (pick k i a) (pick k j b) ≡ power k (λ u v → X (i u) (j v)) a b
  select-power zero X i j a b = refl
  select-power (suc k) X i j a b = trans (minor-⊗ X (power k X) i j (pick k i) (pick k j) a b)
    (⊗-cong {A = λ u v → X (i u) (j v)} (λ _ _ → refl) (select-power k X i j) a b)

  nonzero-power : ∀ x → x ≢ + 0 → ∀ k → x Ring.^ k ≢ + 0
  nonzero-power x h zero ()
  nonzero-power x h (suc k) e =
    Nat.≢-nonZero⁻¹ _ {{Z.i*j≢0 x (x Ring.^ k) {{≢-nonZero h}} {{≢-nonZero (nonzero-power x h k)}}}}
      (cong ∣_∣ e)

power-rank-lower : ∀ {m n} {X : Matrix m n} (s : Result X) k (sk : Result (power k X)) →
  Certificate.r s ^ k ≤ Certificate.r sk
power-rank-lower {X = X} s k sk with Certificate.nonzero s
... | i , j , ne = N.≮⇒≥ λ lt → nonzero-power _ ne (exponent (Certificate.r s) k)
  (trans (sym (det-power k (λ a b → X (i a) (j b))))
    (trans (sym (det-cong (select-power k X i j)))
      (Certificate.larger-zero sk lt (pick k i) (pick k j))))
