{-# OPTIONS --safe --without-K #-}
-- One concrete member of Arithmetic.RankThresholdFamily.rank-threshold-family,
-- with the empty prime list.
--
-- The matrix certificate (the Smith-form witness s and the witness sk for
-- the suc k-fold Kronecker power) is left as a hypothesis: building a
-- concrete Result by running Integer.Smith.smith on an explicit matrix and
-- then evaluating `power 3` is not part of this task, and nothing in the
-- library already constructs one. The height, exponent and bound a < b are
-- concrete; the all-transport over the empty list is checked by refl.
module Arithmetic.RankThresholdFamilyExample where

open import Data.Nat.Base using (ℕ; zero; suc; _*_; _^_; _∸_; _≤_; z≤n; s≤s)
open import Data.List.Base using (List; [])
open import Data.List.Relation.Unary.All using (All; universal) renaming ([] to []ᴬ)
open import Data.List.Relation.Unary.Unique.Propositional using () renaming ([] to []ᵁ)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Algebra.Bundles using (CommutativeRing)
import Data.Integer.Properties as ℤP
private
  Zring = ℤP.+-*-commutativeRing
open import Data.Integer.Base using (∣_∣)
open import Matrix.Base (CommutativeRing.semiring Zring) using (Matrix)
open import Matrix.Kronecker (CommutativeRing.commutativeSemiring Zring) using (power)
open import Matrix.Frobenius (CommutativeRing.commutativeSemiring Zring) using (energy)
open import Integer.Smith using (Result)
open import Arithmetic.PrimeBudget using (budget)
open import Arithmetic.SmithMinor using (module Certificate)
open import Arithmetic.RankThresholdFamily using (rank-threshold-family)

-- a = 1, b = 2, D = 2, h = 1, k = D · a = 2.
module _ {m n} {X : Matrix m n} (s : Result X) where
  open Certificate s using (r)

  module _ (r≥1 : 1 ≤ r) (sk : Result (power 3 X)) where

    e ρ : ℕ → ℕ
    e _ = 0
    ρ _ = 0

    -- 2 ^ 2 · ρ q ≡ 0 ≤ 1 ^ 2 · r ^ 3, for every q.
    bound : ∀ q → 2 ^ 2 * ρ q ≤ 1 ^ 2 * r ^ 3
    bound q = z≤n

    2*1≤2 : 2 * 1 ≤ 2
    2*1≤2 = s≤s (s≤s z≤n)

    member : budget e [] ^ (2 * (2 ∸ 1)) ≤ ∣ energy X ∣ ^ (2 * 3)
    member = rank-threshold-family s r≥1 1 2 2 (s≤s z≤n) (s≤s (s≤s z≤n)) 1 (s≤s z≤n)
      (s≤s (s≤s z≤n)) 2 2*1≤2 sk {[]} e ρ bound []ᴬ []ᵁ []ᴬ

    -- All-transport over the empty list is definitional: no pointwise
    -- inequality is actually used.
    transport-empty : universal bound ([] {A = ℕ}) ≡ []ᴬ
    transport-empty = refl
