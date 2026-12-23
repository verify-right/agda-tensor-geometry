{-# OPTIONS --safe --without-K #-}
-- Conditional halving driver: from an analytic-rank bound to a partition-rank certificate.
--
-- Setting. Objects F (multilinear maps) have a zero count Z F ≤ N among N points, Z F ≥ 1, and
-- Z F = N only for certificates of length 0. `ARankLE q N (Z F) a b` says analytic rank ≤ a/b
-- (`Tensor.BiasHalving`). `PR r F` is a certificate of length r (`Tensor.PartitionRank`); `Split F Fm Fr`
-- says F is the sum of Fm and Fr, and certificates add (`PR-split`).
--
-- Hypothesis `Step C`. Every F with Z F < N splits as Fm + Fr where bias(Fr)² ≥ bias(F)
-- (`Halves`), and a bound ARankLE F a b yields a certificate of Fm of length ℓ with b·ℓ ≤ C·a.
-- THIS IS A HYPOTHESIS, NOT AN AXIOM. The source (Janzer, "Polynomial bound for the partition rank
-- vs the analytic rank of tensors", Prop. 6.1 in the numbering of the notes) proves only an
-- expectation statement over a random decomposition, over a field with enough elements. Nothing here
-- claims that `Step` holds for tensors; it is proved only for the rank model of matrices
-- (`Tensor.HalvingDriverRank`) and is otherwise an assumption of the caller.
--
-- Result `driver`: Step C ⇒ (ARankLE F a b ⇒ ∃ ℓ. PR ℓ F ∧ b·ℓ ≤ 2C·a).
-- Proof: induction on the integer N ∸ Z F. If Z F = N, F has the empty certificate. Otherwise
-- Z F < Z Fr (`halves-strict`), ARankLE Fr a (2b) (`halving`), and the induction hypothesis at
-- (a, 2b) gives b·ℓᵣ ≤ C·a; the main part gives b·ℓₘ ≤ C·a; costs add: ℓ = ℓₘ + ℓᵣ.
open import Data.Nat.Base using (ℕ; zero; suc; _+_; _*_; _∸_; _≤_; _<_; z≤n; s≤s)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; subst; subst₂)
module Tensor.HalvingDriver
  {Obj : Set} (Z : Obj → ℕ) (N q : ℕ)
  (PR : ℕ → Obj → Set) (Split : Obj → Obj → Obj → Set)
  (PR-split : ∀ {F Fm Fr r r′} → Split F Fm Fr → PR r Fm → PR r′ Fr → PR (r + r′) F)
  (Z≤N : ∀ F → Z F ≤ N) (Z≥1 : ∀ F → 1 ≤ Z F) (Z-full : ∀ F → Z F ≡ N → PR 0 F)
  where

open import Data.Nat.Base using (ℕ; zero; suc; _+_; _*_; _∸_; _≤_; _<_; z≤n; s≤s)
open import Data.Nat.Properties
open import Data.Product.Base using (Σ; _×_; _,_; ∃)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; subst; subst₂)
open import Relation.Nullary using (yes; no)
open import Data.Empty using (⊥-elim)
open import Tensor.BiasHalving

-- The exact statement of the hypothesis.
Step : ℕ → Set
Step C = ∀ F → Z F < N →
  Σ Obj λ Fm → Σ Obj λ Fr →
    Split F Fm Fr × Halves (Z Fr) (Z F) N ×
    (∀ a b → ARankLE q N (Z F) a b → Σ ℕ λ ℓ → PR ℓ Fm × b * ℓ ≤ C * a)

private
  halve-≤ : ∀ {x y} → x + x ≤ y + y → x ≤ y
  halve-≤ {x} {y} h with x ≤? y
  ... | yes p = p
  ... | no ¬p = ⊥-elim (<⇒≱ (+-mono-< y<x y<x) h)
    where y<x = ≰⇒> ¬p

  -- b·ℓ ≤ C·a from (b+b)·ℓ ≤ (C+C)·a.
  cancel2 : ∀ b ℓ C a → (b + b) * ℓ ≤ (C + C) * a → b * ℓ ≤ C * a
  cancel2 b ℓ C a h = halve-≤ (subst₂ _≤_ (*-distribʳ-+ ℓ b b) (*-distribʳ-+ a C C) h)

  add-costs : ∀ b ℓ ℓ′ C a → b * ℓ ≤ C * a → b * ℓ′ ≤ C * a → b * (ℓ + ℓ′) ≤ (C + C) * a
  add-costs b ℓ ℓ′ C a h h′ = ≤-trans (≤-reflexive (*-distribˡ-+ b ℓ ℓ′))
    (≤-trans (+-mono-≤ h h′) (≤-reflexive (sym (*-distribʳ-+ a C C))))

  strict : ∀ n R → 1 ≤ n → n < N → Halves R n N → n < R
  strict (suc t) R (s≤s _) lt h = halves-strict {R} {t} {N} lt h

  go : ∀ C → Step C → ∀ k F → N ∸ Z F ≤ k → ∀ a b → ARankLE q N (Z F) a b →
       Σ ℕ λ ℓ → PR ℓ F × b * ℓ ≤ (C + C) * a
  go C st k F fuel a b ar with Z F ≟ N
  ... | yes e = 0 , Z-full F e , subst (_≤ (C + C) * a) (sym (*-zeroʳ b)) z≤n
  ... | no ne = rec k fuel
    where
    lt : Z F < N
    lt = ≤∧≢⇒< (Z≤N F) ne
    rec : ∀ k → N ∸ Z F ≤ k → Σ ℕ λ ℓ → PR ℓ F × b * ℓ ≤ (C + C) * a
    rec zero fuel = ⊥-elim (<⇒≱ lt (m∸n≡0⇒m≤n (n≤0⇒n≡0 fuel)))
    rec (suc k′) fuel with st F lt
    ... | Fm , Fr , sp , hv , cert with cert a b ar
    ...   | ℓm , pm , cm with go C st k′ Fr
            (≤-pred (≤-trans (∸-monoʳ-< (strict (Z F) (Z Fr) (Z≥1 F) lt hv) (Z≤N Fr)) fuel))
            a (b + b) (halving {q} {N} {Z Fr} {Z F} {a} {b} hv ar)
    ...     | ℓr , pr , cr = ℓm + ℓr , PR-split sp pm pr , add-costs b ℓm ℓr C a cm (cancel2 b ℓr C a cr)

-- Step C ⇒ analytic rank ≤ a/b gives partition rank certificate of cost b·ℓ ≤ 2C·a.
driver : ∀ C → Step C → ∀ F a b → ARankLE q N (Z F) a b → Σ ℕ λ ℓ → PR ℓ F × b * ℓ ≤ (C + C) * a
driver C st F = go C st (N ∸ Z F) F ≤-refl
