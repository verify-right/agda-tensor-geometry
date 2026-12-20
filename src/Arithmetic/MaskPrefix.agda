{-# OPTIONS --safe --without-K #-}
-- Prepend k fresh outside sites to a Fin subset.
-- Eto, The Integers We Thought We Knew, §3 (site relabelling) and
-- Appendix A.1(a) (auxiliary points added before a submodularity push).
-- https://hexagonmath.org/pdf/2612.04265v1#page=8
-- https://hexagonmath.org/pdf/2612.04265v1#page=43
module Arithmetic.MaskPrefix where

open import Data.Nat.Base using (ℕ; zero; suc; _+_)
open import Data.Fin.Base as F using (Fin; _↑ʳ_)
open import Data.Fin.Subset
  using (Subset; outside; _∈_; _⊆_; _∩_; _∪_; ⁅_⁆; Nonempty)
open import Data.Vec.Base using (_++_; replicate; _∷_; [])
open import Data.Vec.Base using () renaming (there to vthere)
open import Data.Product.Base using (∃; _,_; _×_)
open import Relation.Binary.PropositionalEquality
  using (_≡_; refl; cong; sym; subst)

private
  variable
    n : ℕ

-- k fresh outside bits, then the original subset unchanged.
-- Matches the ConvexSites convention: every original index keeps its
-- membership, every fresh index starts outside the mask.
prefix : (k : ℕ) → Subset n → Subset (k + n)
prefix k A = replicate k outside ++ A

-- Original membership lifts to the shifted index k ↑ʳ i.
reflect-∈ : (k : ℕ) (A : Subset n) (i : Fin n) → i ∈ A → (k ↑ʳ i) ∈ prefix k A
reflect-∈ zero    A i h = h
reflect-∈ (suc k) A i h = vthere (reflect-∈ k A i h)

-- The lift reflects back: only shifted indices of prefix k A witness
-- membership of the original index, never a fresh one.
reflect-∈⁻¹ : (k : ℕ) (A : Subset n) (i : Fin n) →
              (k ↑ʳ i) ∈ prefix k A → i ∈ A
reflect-∈⁻¹ zero    A i h           = h
reflect-∈⁻¹ (suc k) A i (vthere h)  = reflect-∈⁻¹ k A i h

-- Every member of prefix k A is a shifted member of A: no fresh site
-- is ever inside. This both excludes the k fresh positions and gives
-- the converse of reflect-∈ for an arbitrary (unshifted) index.
locate : (k : ℕ) (A : Subset n) (j : Fin (k + n)) → j ∈ prefix k A →
         ∃ λ i → (j ≡ k ↑ʳ i) × (i ∈ A)
locate zero    A j       h           = j , refl , h
locate (suc k) A F.zero  ()
locate (suc k) A (F.suc j) (vthere h) with locate k A j h
... | i , eq , hi = i , cong F.suc eq , hi

-- Preservation of inclusion.
⊆-prefix : (k : ℕ) (A B : Subset n) → A ⊆ B → prefix k A ⊆ prefix k B
⊆-prefix k A B A⊆B {j} h with locate k A j h
... | i , eq , hi = subst (_∈ prefix k B) (sym eq) (reflect-∈ k B i (A⊆B hi))

-- Preservation of intersection.
prefix-∩ : (k : ℕ) (A B : Subset n) → prefix k (A ∩ B) ≡ prefix k A ∩ prefix k B
prefix-∩ zero    A B = refl
prefix-∩ (suc k) A B = cong (outside ∷_) (prefix-∩ k A B)

-- Preservation of union.
prefix-∪ : (k : ℕ) (A B : Subset n) → prefix k (A ∪ B) ≡ prefix k A ∪ prefix k B
prefix-∪ zero    A B = refl
prefix-∪ (suc k) A B = cong (outside ∷_) (prefix-∪ k A B)

-- Preservation of a singleton: the shifted site stays a singleton.
prefix-⁅⁆ : (k : ℕ) (i : Fin n) → prefix k ⁅ i ⁆ ≡ ⁅ k ↑ʳ i ⁆
prefix-⁅⁆ zero    i = refl
prefix-⁅⁆ (suc k) i = cong (outside ∷_) (prefix-⁅⁆ k i)

-- Preservation of inhabitedness, in both directions.
Nonempty-prefix : (k : ℕ) (A : Subset n) → Nonempty A → Nonempty (prefix k A)
Nonempty-prefix k A (i , hi) = k ↑ʳ i , reflect-∈ k A i hi

Nonempty-prefix⁻¹ : (k : ℕ) (A : Subset n) → Nonempty (prefix k A) → Nonempty A
Nonempty-prefix⁻¹ k A (j , hj) with locate k A j hj
... | i , _ , hi = i , hi
