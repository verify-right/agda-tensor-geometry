{-# OPTIONS --safe --without-K #-}

-- Coordinates of a binary word.  A word w : Vec Bool n splits a vector
-- of length n into the subsequence at the positions where w is true and
-- the subsequence where w is false, preserving order.  Merging
-- interleaves two such subsequences back according to w.  The two maps
-- are mutually inverse, so Vec A n ≅ Vec A (ones w) × Vec A (zeros w).

module Arithmetic.WordCoordinates where

open import Data.Bool.Base using (Bool; true; false)
open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Data.Vec.Base using (Vec; []; _∷_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong)

-- Number of true and false letters of a word.
ones zeros : ∀ {n} → Vec Bool n → ℕ
ones []          = zero
ones (true  ∷ w) = suc (ones w)
ones (false ∷ w) = ones w
zeros []          = zero
zeros (true  ∷ w) = zeros w
zeros (false ∷ w) = suc (zeros w)

module _ {a} {A : Set a} where

  split : ∀ {n} (w : Vec Bool n) → Vec A n → Vec A (ones w) × Vec A (zeros w)
  split []          []       = [] , []
  split (true  ∷ w) (x ∷ xs) with split w xs
  ... | ys , zs = x ∷ ys , zs
  split (false ∷ w) (x ∷ xs) with split w xs
  ... | ys , zs = ys , x ∷ zs

  merge : ∀ {n} (w : Vec Bool n) → Vec A (ones w) → Vec A (zeros w) → Vec A n
  merge []          []       []       = []
  merge (true  ∷ w) (y ∷ ys) zs       = y ∷ merge w ys zs
  merge (false ∷ w) ys       (z ∷ zs) = z ∷ merge w ys zs

  merge-split : ∀ {n} (w : Vec Bool n) (xs : Vec A n) →
                merge w (proj₁ (split w xs)) (proj₂ (split w xs)) ≡ xs
  merge-split []          []       = refl
  merge-split (true  ∷ w) (x ∷ xs) = cong (x ∷_) (merge-split w xs)
  merge-split (false ∷ w) (x ∷ xs) = cong (x ∷_) (merge-split w xs)

  split-merge : ∀ {n} (w : Vec Bool n) (ys : Vec A (ones w)) (zs : Vec A (zeros w)) →
                split w (merge w ys zs) ≡ (ys , zs)
  split-merge []          []       []       = refl
  split-merge (true  ∷ w) (y ∷ ys) zs       = cong (λ p → y ∷ proj₁ p , proj₂ p) (split-merge w ys zs)
  split-merge (false ∷ w) ys       (z ∷ zs) = cong (λ p → proj₁ p , z ∷ proj₂ p) (split-merge w ys zs)

-- Example: the word 1 0 1 0 separates odd and even positions.
private
  example-split : split (true ∷ false ∷ true ∷ false ∷ []) (1 ∷ 2 ∷ 3 ∷ 4 ∷ [])
                ≡ ((1 ∷ 3 ∷ []) , (2 ∷ 4 ∷ []))
  example-split = refl
