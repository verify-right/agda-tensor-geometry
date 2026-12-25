{-# OPTIONS --safe --without-K #-}
module Arithmetic.FermionStateCount where

-- Counting fermionic states of doubled energy at most H on n modes.
--
--   D n H     = |{x : State n | energy x ≤ H}|          (`enumerate`)
--   Q n k H   = |{x : State n | energy x ≤ H, degree x = k}|
--
-- Lemma 1 (support, cleared): degree x · degree x ≤ energy x, because k
-- occupied modes cost at least 1 + 3 + … + (2k−1) = k².  Hence every state
-- of energy ≤ H has degree ≤ r whenever H < (r+1)².
-- Source: C2 plan, Lemma 1 (fermionic-state-count-C2-reviewed.md §2).

open import Arithmetic.FermionBasis using (State; degree)
open import Arithmetic.FermionEnergy using (weightFrom; energy; enumerate; allStates; complete; sound; all-complete)
open import Data.Nat.Base using (ℕ; zero; suc; _+_; _*_; _≤_; _<_; z≤n; s≤s)
open import Data.Nat.Properties using (_≟_; _≤?_; ≤-trans; ≤-reflexive; ≤-refl; m≤m+n; +-monoʳ-≤; *-mono-≤; <⇒≱; ≤-<-trans; ≰⇒>; <⇒≤)
open import Data.Nat.Tactic.RingSolver using (solve-∀)
open import Data.Bool.Base using (Bool; true; false)
open import Data.Vec.Base using (Vec; []; _∷_; replicate)
open import Data.List.Base using (List; []; _∷_; _++_; map; filter; length)
open import Data.List.Properties using (length-filter)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Membership.Propositional.Properties using (∈-map⁻; ∈-++⁻; ∈-filter⁻; ∈-filter⁺)
open import Data.List.Relation.Unary.Unique.Propositional using (Unique)
open import Data.List.Relation.Unary.Unique.Propositional.Properties using (map⁺; ++⁺; filter⁺)
open import Data.List.Relation.Binary.Disjoint.Propositional using (Disjoint)
open import Data.List.Relation.Unary.AllPairs using ([]; _∷_)
open import Data.List.Relation.Unary.All using ([])
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Sum.Base using (inj₁; inj₂)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Data.Empty using (⊥-elim)
open import Relation.Nullary using (Dec; yes; no; ¬_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong; trans; sym; subst)
open import Arithmetic.ListCardinality using (length-⊆)

private variable
  n : ℕ

------------------------------------------------------------------------
-- Definitions

D : ℕ → ℕ → ℕ
D n H = length (enumerate {n} H)

Q : ℕ → ℕ → ℕ → ℕ
Q n k H = length (filter (λ x → degree x ≟ k) (enumerate {n} H))

Q≤D : ∀ n k H → Q n k H ≤ D n H
Q≤D n k H = length-filter (λ x → degree x ≟ k) (enumerate {n} H)

------------------------------------------------------------------------
-- The enumerations have no repeated state

Unique-allStates : ∀ n → Unique (allStates n)
Unique-allStates zero    = [] ∷ []
Unique-allStates (suc n) =
  ++⁺ (map⁺ (λ { refl → refl }) (Unique-allStates n))
      (map⁺ (λ { refl → refl }) (Unique-allStates n))
      disj
  where
  disj : Disjoint (map (false ∷_) (allStates n)) (map (true ∷_) (allStates n))
  disj (a , b) with ∈-map⁻ (false ∷_) a | ∈-map⁻ (true ∷_) b
  ... | _ , _ , refl | _ , _ , ()

Unique-enumerate : ∀ n H → Unique (enumerate {n} H)
Unique-enumerate n H = filter⁺ (λ x → energy x ≤? H) (Unique-allStates n)

------------------------------------------------------------------------
-- Lemma 1: k occupied modes cost at least k²

private
  step-false : ∀ k p → k * k + 2 * p * k ≤ k * k + 2 * suc p * k
  step-false k p = ≤-trans (m≤m+n _ (2 * k)) (≤-reflexive (sym (a k p)))
    where
    a : ∀ k p → k * k + 2 * suc p * k ≡ (k * k + 2 * p * k) + 2 * k
    a = solve-∀

  step-nil : ∀ p → 0 * 0 + 2 * p * 0 ≡ 0
  step-nil = solve-∀

  step-true : ∀ k p → suc k * suc k + 2 * p * suc k ≡ (2 * p + 1) + (k * k + 2 * suc p * k)
  step-true = solve-∀

degree²-weightFrom : ∀ p (x : State n) → degree x * degree x + 2 * p * degree x ≤ weightFrom p x
degree²-weightFrom p [] = ≤-reflexive (step-nil p)
degree²-weightFrom p (false ∷ x) =
  ≤-trans (step-false (degree x) p) (degree²-weightFrom (suc p) x)
degree²-weightFrom p (true ∷ x) =
  ≤-trans (≤-reflexive (step-true (degree x) p))
    (+-monoʳ-≤ (2 * p + 1) (degree²-weightFrom (suc p) x))

-- Lemma 1 (cleared form).
degree²≤energy : (x : State n) → degree x * degree x ≤ energy x
degree²≤energy x = ≤-trans (m≤m+n _ (2 * 0 * degree x)) (degree²-weightFrom 0 x)

-- Every state of energy ≤ H < (r+1)² has degree ≤ r.
degree-support : ∀ {n r H} → H < suc r * suc r → ∀ {x : State n} → x ∈ enumerate H → degree x ≤ r
degree-support {n} {r} {H} H< {x} mem with degree x ≤? r
... | yes d≤r = d≤r
... | no  d≰r = ⊥-elim (<⇒≱ H< (≤-trans (≤-trans (*-mono-≤ d>r d>r) (degree²≤energy x)) ≤H))
  where
  d>r : suc r ≤ degree x
  d>r = ≰⇒> d≰r
  ≤H : energy x ≤ H
  ≤H = proj₂ (∈-filter⁻ (λ y → energy y ≤? H) {xs = allStates n} mem)
