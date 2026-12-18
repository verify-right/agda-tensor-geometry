{-# OPTIONS --safe --without-K #-}
-- Variable-size blocks indexed by subsets, flattened to one finite index.
--
-- For ν : Subset m → ℕ put total ν = Σ_{A ⊆ {0,…,m−1}} ν A, summing the branch without index 0 first
-- (`Presentation.DeletionMatrix.sumV` order). `inject A k : Fin (total ν)` places the k-th element of block A, and
-- `locate` reads a flat index back as a pair (A, k); the two are mutually inverse (`locate-inject`, `inject-locate`).
-- This is the index set of a direct sum ⊕_A F^{ν A} with blocks of different sizes.
module Finite.SubsetBlocks where

open import Data.Nat.Base using (ℕ; zero; suc; _+_)
open import Data.Fin.Base using (Fin; _↑ˡ_; _↑ʳ_; splitAt)
import Data.Fin.Properties as FP
open import Data.Vec.Base using (Vec; []; _∷_)
open import Data.Bool.Base using (Bool; true; false)
open import Data.Product.Base using (Σ; _,_; proj₁; proj₂)
open import Data.Sum.Base using (inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂)

Subset : ℕ → Set
Subset m = Vec Bool m

total : ∀ {m} → (Subset m → ℕ) → ℕ
total {zero} ν = ν []
total {suc m} ν = total (λ A → ν (false ∷ A)) + total (λ A → ν (true ∷ A))

inject : ∀ {m} (ν : Subset m → ℕ) (A : Subset m) → Fin (ν A) → Fin (total ν)
inject {zero} ν [] k = k
inject {suc m} ν (false ∷ A) k = inject (λ B → ν (false ∷ B)) A k ↑ˡ total (λ B → ν (true ∷ B))
inject {suc m} ν (true ∷ A) k = total (λ B → ν (false ∷ B)) ↑ʳ inject (λ B → ν (true ∷ B)) A k

locate : ∀ {m} (ν : Subset m → ℕ) → Fin (total ν) → Σ (Subset m) λ A → Fin (ν A)
locate {zero} ν k = [] , k
locate {suc m} ν k with splitAt (total (λ A → ν (false ∷ A))) k
... | inj₁ i = let p = locate (λ A → ν (false ∷ A)) i in false ∷ proj₁ p , proj₂ p
... | inj₂ j = let p = locate (λ A → ν (true ∷ A)) j in true ∷ proj₁ p , proj₂ p

-- Flat index → (block, position) → flat index is the identity.
inject-locate : ∀ {m} (ν : Subset m → ℕ) (k : Fin (total ν)) → inject ν (proj₁ (locate ν k)) (proj₂ (locate ν k)) ≡ k
inject-locate {zero} ν k = refl
inject-locate {suc m} ν k with splitAt (total (λ A → ν (false ∷ A))) k in e
... | inj₁ i = trans (cong (_↑ˡ total (λ B → ν (true ∷ B))) (inject-locate (λ A → ν (false ∷ A)) i))
                     (trans (cong (λ s → Data.Sum.Base.[ _↑ˡ total (λ B → ν (true ∷ B)) , total (λ B → ν (false ∷ B)) ↑ʳ_ ]′ s) (sym e))
                            (FP.join-splitAt (total (λ A → ν (false ∷ A))) (total (λ A → ν (true ∷ A))) k))
... | inj₂ j = trans (cong (total (λ B → ν (false ∷ B)) ↑ʳ_) (inject-locate (λ A → ν (true ∷ A)) j))
                     (trans (cong (λ s → Data.Sum.Base.[ _↑ˡ total (λ B → ν (true ∷ B)) , total (λ B → ν (false ∷ B)) ↑ʳ_ ]′ s) (sym e))
                            (FP.join-splitAt (total (λ A → ν (false ∷ A))) (total (λ A → ν (true ∷ A))) k))

-- Pair → flat index → pair is the identity (block and position together).
locate-inject : ∀ {m} (ν : Subset m → ℕ) (A : Subset m) (k : Fin (ν A)) → locate ν (inject ν A k) ≡ (A , k)
locate-inject {zero} ν [] k = refl
locate-inject {suc m} ν (false ∷ A) k
  rewrite FP.splitAt-↑ˡ (total (λ B → ν (false ∷ B))) (inject (λ B → ν (false ∷ B)) A k) (total (λ B → ν (true ∷ B)))
  = cong (λ q → false ∷ proj₁ q , proj₂ q) (locate-inject (λ B → ν (false ∷ B)) A k)
locate-inject {suc m} ν (true ∷ A) k
  rewrite FP.splitAt-↑ʳ (total (λ B → ν (false ∷ B))) (total (λ B → ν (true ∷ B))) (inject (λ B → ν (true ∷ B)) A k)
  = cong (λ q → true ∷ proj₁ q , proj₂ q) (locate-inject (λ B → ν (true ∷ B)) A k)
