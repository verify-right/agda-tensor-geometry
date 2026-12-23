{-# OPTIONS --safe --without-K #-}
-- A model of `Tensor.HalvingDriver` in which the hypothesis `Step 1` holds (d = 1, matrices).
--
-- For a matrix of rank ρ over a field with q elements acting on n coordinates, the kernel has q^(n-ρ)
-- elements among N = q^n points, so the zero count is Z ρ = q^(n ∸ ρ) (the counting fact is
-- `LinearAlgebra.ImageCount`/`fibre-cardinality`; here it is the definition of the model, see below).
-- Rank-bias arithmetic (`rank-bias`): ARankLE q (q^n) (q^(n∸ρ)) a b implies b·ρ ≤ a, so a bound
-- "analytic rank ≤ a/b" bounds the rank. Hence `Step 1` holds with Fm = F and Fr = 0 (`step-1`), and
-- the driver returns a certificate of length ρ itself (`matrix-driver`).
--
-- Status: PROVED for the abstract model Obj = rank ρ ∈ Fin (n+1). NOT PROVED: that the zero count
-- `Tensor.AnalyticBias.Zero` of a matrix equals q^(n ∸ rank) and that a rank-ρ matrix has a
-- `Tensor.PartitionRank.PR ρ` certificate; these two facts connect this model to actual tensors.
-- No claim about d ≥ 2 is made.
open import Data.Nat.Base using (ℕ; zero; suc; _+_; _*_; _∸_; _^_; _≤_; _<_; z≤n; s≤s; NonZero; >-nonZero)
module Tensor.HalvingDriverRank (q n : ℕ) (1<q : 1 < q) where

open import Data.Nat.Properties
open import Data.Fin.Base using (Fin; toℕ) renaming (zero to fz; suc to fs)
open import Data.Fin.Properties using (toℕ<n)
open import Data.Product.Base using (Σ; _×_; _,_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; subst; subst₂)
open import Relation.Nullary using (yes; no)
open import Data.Empty using (⊥-elim)
open import Tensor.BiasHalving
open import Data.Nat.Tactic.RingSolver using (solve-∀)

N : ℕ
N = q ^ n

private
  instance _ : NonZero q
  _ = >-nonZero (<-trans (s≤s z≤n) 1<q)

  ^-reflect : ∀ {x y} → q ^ x ≤ q ^ y → x ≤ y
  ^-reflect {x} {y} h with x ≤? y
  ... | yes p = p
  ... | no ¬p = ⊥-elim (<⇒≱ (^-monoʳ-< q 1<q (≰⇒> ¬p)) h)

Z : Fin (suc n) → ℕ
Z ρ = q ^ (n ∸ toℕ ρ)

-- Rank-bias arithmetic: bias ≥ q^(-a/b) bounds the rank by a/b.
rank-bias : ∀ ρ a b → ARankLE q N (Z ρ) a b → toℕ ρ * b ≤ a
rank-bias ρ a b h = +-cancelˡ-≤ ((n ∸ toℕ ρ) * b) _ _ (subst₂ _≤_ eq₁ eq₂ (^-reflect h′))
  where
  r = toℕ ρ
  r≤n : r ≤ n
  r≤n = ≤-pred (toℕ<n ρ)
  h′ : q ^ (n * b) ≤ q ^ (a + (n ∸ r) * b)
  h′ = subst₂ _≤_ (^-*-assoc q n b)
         (trans (cong (q ^ a *_) (^-*-assoc q (n ∸ r) b)) (sym (^-distribˡ-+-* q a ((n ∸ r) * b)))) h
  eq₁ : n * b ≡ (n ∸ r) * b + r * b
  eq₁ = trans (cong (_* b) (sym (m∸n+n≡m r≤n))) (*-distribʳ-+ b (n ∸ r) r)
  eq₂ : a + (n ∸ r) * b ≡ (n ∸ r) * b + a
  eq₂ = +-comm a ((n ∸ r) * b)

Z≤N : ∀ ρ → Z ρ ≤ N
Z≤N ρ = ^-monoʳ-≤ q (m∸n≤m n (toℕ ρ))

Z≥1 : ∀ ρ → 1 ≤ Z ρ
Z≥1 ρ = m^n>0 q (n ∸ toℕ ρ)

PR : ℕ → Fin (suc n) → Set
PR ℓ ρ = toℕ ρ ≤ ℓ

Split : Fin (suc n) → Fin (suc n) → Fin (suc n) → Set
Split F Fm Fr = Fm ≡ F × Fr ≡ fz

PR-split : ∀ {F Fm Fr r r′} → Split F Fm Fr → PR r Fm → PR r′ Fr → PR (r + r′) F
PR-split (refl , _) p _ = ≤-trans p (m≤m+n _ _)

Z-full : ∀ ρ → Z ρ ≡ N → PR 0 ρ
Z-full ρ e = aux (toℕ ρ) (≤-pred (toℕ<n ρ)) e
  where
  aux : ∀ r → r ≤ n → q ^ (n ∸ r) ≡ N → r ≤ 0
  aux zero    _  _ = z≤n
  aux (suc r) le e = ⊥-elim (<-irrefl e (^-monoʳ-< q 1<q (∸-monoʳ-< (s≤s z≤n) le)))

open import Tensor.HalvingDriver Z N q PR Split PR-split Z≤N Z≥1 Z-full public

-- The hypothesis with C = 1 holds in the model: Fm = F, Fr = 0.
step-1 : Step 1
step-1 F lt = F , fz , (refl , refl) , halves , cert
  where
  halves : Halves (Z fz) (Z F) N
  halves = *-monoˡ-≤ N (Z≤N F)
  cert : ∀ a b → ARankLE q N (Z F) a b → Σ ℕ λ ℓ → PR ℓ F × b * ℓ ≤ 1 * a
  cert a b h = toℕ F , ≤-refl , subst₂ _≤_ (*-comm (toℕ F) b) (sym (+-identityʳ a)) (rank-bias F a b h)
    where open import Data.Nat.Properties using (*-comm)

-- Matrices: analytic rank ≤ a/b gives a certificate of length ℓ with b·ℓ ≤ 2a.
matrix-driver : ∀ F a b → ARankLE q N (Z F) a b → Σ ℕ λ ℓ → PR ℓ F × b * ℓ ≤ (1 + 1) * a
matrix-driver = driver 1 step-1
