{-# OPTIONS --safe --without-K #-}
-- Valuation profiles of diagonal matrices over a discrete valuation ring.
--
-- A diagonal matrix diag(π^a₁, …, π^aₙ) is recorded by its exponent list a. Over a DVR with
-- uniformizer π, the image of the matrix modulo π^k is ⊕ᵢ π^min(aᵢ,k)R / π^k R, which has
--   • minimal generator count  C_a(k) = #{i | aᵢ < k}   (`cum`),
--   • length (log_q of the cardinality for residue field size q)  Σᵢ max(k − aᵢ, 0)  (`excess`).
-- This module proves the combinatorics of these two numbers: the length is the running sum of
-- the counts (`excess-suc`), and both are additive under direct sums (list append).
module Arithmetic.Profile where

open import Algebra.FoldMap as FoldMap using (rules)
open import Data.Nat.Base using (ℕ; zero; suc; _+_; _∸_; _<_; _≤_; _*_)
open import Data.Nat.Properties using (0∸n≡0; +-0-monoid; +-assoc; +-comm; +-identityʳ; ≤-refl; +-mono-≤; *-distribˡ-+)
open import Data.List.Base using (List; []; _∷_; _++_)
open import Data.Bool.Base using (Bool; true; false; if_then_else_)
open import Relation.Nullary.Decidable using (does)
open import Data.Nat.Properties using (_<?_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong; cong₂; sym; trans)
open import Data.Product.Base using (_×_; _,_)

-- 1 if a < k, else 0.
ind : ℕ → ℕ → ℕ
ind a k = if does (a <? k) then 1 else 0

-- Number of exponents below k.
cum : List ℕ → ℕ → ℕ
cum [] k = 0
cum (a ∷ as) k = ind a k + cum as k

-- Σ max(k − aᵢ, 0).
excess : List ℕ → ℕ → ℕ
excess [] k = 0
excess (a ∷ as) k = (k ∸ a) + excess as k

cum-++ : ∀ as bs k → cum (as ++ bs) k ≡ cum as k + cum bs k
cum-++ as bs k = FoldMap.Laws.++-homo +-0-monoid {h = λ as → cum as k} (rules refl λ _ _ → refl) as bs

excess-++ : ∀ as bs k → excess (as ++ bs) k ≡ excess as k + excess bs k
excess-++ as bs k = FoldMap.Laws.++-homo +-0-monoid {h = λ as → excess as k} (rules refl λ _ _ → refl) as bs

-- max(k+1−a,0) = max(k−a,0) + [a < k+1].
step : ∀ a k → suc k ∸ a ≡ (k ∸ a) + ind a (suc k)
step zero k = sym (+-comm′ k)
  where +-comm′ : ∀ k → k + 1 ≡ suc k
        +-comm′ k = trans (+-comm k 1) refl
step (suc a) zero = 0∸n≡0 a
step (suc a) (suc k) = step a k

-- The length is the running sum of the counts: Σ_{j ≤ k} C_a(j) with C_a(j) = #{aᵢ < j}.
excess-suc : ∀ as k → excess as (suc k) ≡ excess as k + cum as (suc k)
excess-suc [] k = refl
excess-suc (a ∷ as) k = trans (cong₂ _+_ (step a k) (excess-suc as k)) (swap (k ∸ a) (ind a (suc k)) (excess as k) (cum as (suc k)))
  where
  open import Data.Nat.Solver using (module +-*-Solver)
  open +-*-Solver
  swap : ∀ x y z w → (x + y) + (z + w) ≡ (x + z) + (y + w)
  swap = solve 4 (λ x y z w → (x :+ y) :+ (z :+ w) := (x :+ z) :+ (y :+ w)) refl

-- Example: T = diag(1, π) and Q = diag(1, π²) modulo π³. Profiles [0,1] and [0,2].
private
  T Q : List ℕ
  T = 0 ∷ 1 ∷ []
  Q = 0 ∷ 2 ∷ []

  counts : cum T 1 ≡ 1 × cum T 2 ≡ 2 × cum Q 2 ≡ 1 × cum Q 3 ≡ 2
  counts = refl , refl , refl , refl

  length-T-Q : excess T 3 ≡ 5 × excess Q 3 ≡ 4
  length-T-Q = refl , refl
