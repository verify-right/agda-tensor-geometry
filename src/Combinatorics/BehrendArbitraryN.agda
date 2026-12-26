{-# OPTIONS --safe --without-K #-}
-- Behrend sets as `ProgressionFree` predicates, inside any interval [0, N) with N ≥ 2^(s²).
--
-- `BehrendCleared.behrend-cleared j u` gives a duplicate-free list L ⊆ [0, N₀), N₀ = 2^(s²),
-- s = 4j + u + 4, with N₀^j ≤ |L|^(j+1) (k = j + 1).  Since [0, N₀) ⊆ [0, N) for N ≥ N₀, the same L
-- lies in [0, N); the bound stays relative to N₀.  A bound N^j ≤ |L|^(j+1) for N > N₀ does not follow
-- from this and is not claimed.  Choosing, for a given N, the largest s with 2^(s²) ≤ N loses a factor
-- depending on N/N₀, which this module does not quantify.
module Combinatorics.BehrendArbitraryN where

open import Data.Nat.Base using (ℕ; suc; _+_; _*_; _^_; _≤_; _<_)
open import Data.Nat.Properties using (<-≤-trans)
open import Data.List.Base using (List; length)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.Unique.Propositional using (Unique)
open import Data.Product.Base using (Σ; _×_; _,_)
open import Arithmetic.TriangleSupport using (ProgressionFree)
open import Combinatorics.BehrendCleared

-- Adapter: the list-membership predicate of an `APFree` list is `ProgressionFree`.
apfree⇒progressionFree : ∀ {L} → APFree L → ProgressionFree (_∈ L)
apfree⇒progressionFree ap = ap

-- N₀ = 2^(s²) with s = 4j + u + 4.
N₀ : ℕ → ℕ → ℕ
N₀ j u = 2 ^ (suc (4 * j + u + 3) * suc (4 * j + u + 3))

-- Generic in the bounds, so that `behrend-cleared` is never normalised.
private
  widen : ∀ {B N} {P : List ℕ → Set} → B ≤ N →
    (Σ (List ℕ) λ L → Unique L × APFree L × (∀ {a} → a ∈ L → a < B) × P L) →
    Σ (List ℕ) λ L → Unique L × ProgressionFree (_∈ L) × (∀ {a} → a ∈ L → a < N) × P L
  widen B≤N (L , uq , ap , bnd , sz) =
    L , uq , apfree⇒progressionFree ap , (λ a∈ → <-≤-trans (bnd a∈) B≤N) , sz

behrend-interval : ∀ j u N → N₀ j u ≤ N →
  Σ (List ℕ) λ L → Unique L × ProgressionFree (_∈ L) × (∀ {a} → a ∈ L → a < N) ×
    N₀ j u ^ j ≤ length L ^ suc j
behrend-interval j u N N₀≤N = widen N₀≤N (behrend-cleared j u)
