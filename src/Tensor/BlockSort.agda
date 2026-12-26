{-# OPTIONS --safe --without-K #-}
-- Every word is a permutation of its block form.
--
-- Problem.  A word w₁…w_k over the letters 0,…,m−1 is to be sorted by letter: the
-- result lists the letter 0 as often as it occurs, then the letter 1, and so on.
-- `sort-↭` shows that the list `map f w` is a permutation (`_↭_`) of the block list
-- `blockList f (counts w)`, which holds `counts w i` copies of `f i` for each letter i, in
-- the order of the letters.  The statement is generic in the entries f i.
--
-- Method.  `counts` is built by `bump`, which adds one to the count of a letter.
-- Inserting one letter in front of a block list is the same as bumping its count
-- (`insert-↭`); the proof is induction on the alphabet size using `shift` of the
-- standard library.  Counts are functions Fin m → ℕ, so no sorting algorithm is needed.
module Tensor.BlockSort where

open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.List.Base using (List; []; _∷_; _++_; replicate; map)
open import Data.List.Relation.Binary.Permutation.Propositional using (_↭_; refl; prep; trans; ↭-sym)
open import Data.List.Relation.Binary.Permutation.Propositional.Properties using (shift; ++⁺ˡ)
open import Function.Base using (_∘_)

-- Add one to the count of a letter.
bump : ∀ {m} → Fin m → (Fin m → ℕ) → Fin m → ℕ
bump zero    c zero    = suc (c zero)
bump zero    c (suc i) = c (suc i)
bump (suc y) c zero    = c zero
bump (suc y) c (suc i) = bump y (c ∘ suc) i

-- Number of occurrences of each letter.
counts : ∀ {m} → List (Fin m) → Fin m → ℕ
counts []       = λ _ → 0
counts (x ∷ xs) = bump x (counts xs)

-- c i copies of f i for i = 0, 1, …
blockList : ∀ {A : Set} {m} → (Fin m → A) → (Fin m → ℕ) → List A
blockList {m = zero}  f c = []
blockList {m = suc m} f c = replicate (c zero) (f zero) ++ blockList (f ∘ suc) (c ∘ suc)

empty-↭ : ∀ {A : Set} {m} (f : Fin m → A) → [] ↭ blockList f (λ _ → 0)
empty-↭ {m = zero}  f = refl
empty-↭ {m = suc m} f = empty-↭ (f ∘ suc)

insert-↭ : ∀ {A : Set} {m} (f : Fin m → A) (x : Fin m) (c : Fin m → ℕ) →
  f x ∷ blockList f c ↭ blockList f (bump x c)
insert-↭ f zero    c = refl
insert-↭ f (suc y) c =
  trans (↭-sym (shift (f (suc y)) (replicate (c zero) (f zero)) (blockList (f ∘ suc) (c ∘ suc))))
        (++⁺ˡ (replicate (c zero) (f zero)) (insert-↭ (f ∘ suc) y (c ∘ suc)))

-- Sorting a word into blocks.
sort-↭ : ∀ {A : Set} {m} (f : Fin m → A) (w : List (Fin m)) →
  map f w ↭ blockList f (counts w)
sort-↭ f []       = empty-↭ f
sort-↭ f (x ∷ w) = trans (prep (f x) (sort-↭ f w)) (insert-↭ f x (counts w))
