{-# OPTIONS --safe --without-K #-}
-- Sorting decreasingly maximises every prefix sum.
--
-- For any integer list xs and every k, P k xs ≤ P k (sort xs), where sort is decreasing insertion sort
-- (`Arithmetic.SortedConcat`). Hence a ⊕ b dominates every arrangement of the parts of a and b: in
-- particular P k (a ++ b) ≤ P k (a ⊕ b) (`⊕-dominates`), with equal totals (`⊕-total`).
-- This is the upper bound of the polygon sandwich of Cornut–Peche Irissarry §1.5 at the level of value
-- lists (a rearrangement is majorised by its decreasing sort; Hardy–Littlewood–Pólya, Inequalities, §10.2).
-- The module-theoretic statement (types of exact sequences) is not proved here.
module Arithmetic.SortDominance where

open import Data.List.Base using (List; []; _∷_; _++_)
open import Relation.Binary.PropositionalEquality using (_≡_)
open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Integer.Base using (ℤ; _+_; _≤_)
import Data.Integer.Properties as ZP
open import Relation.Nullary using (yes; no)
open import Relation.Binary.Bundles using (DecTotalOrder)
open import Arithmetic.Majorization using (P)
open import Arithmetic.SortedConcat using (≥-order; _⊕_)
open import Data.List.Sort.InsertionSort.Base ≥-order using (insert; sort)

insert-dom : ∀ k x ys → P k (x ∷ ys) ≤ P k (insert x ys)
insert-dom zero x ys = ZP.≤-refl
insert-dom (suc k) x [] = ZP.≤-refl
insert-dom (suc k) x (y ∷ ys) with DecTotalOrder._≤?_ ≥-order x y
... | yes _ = ZP.≤-refl
... | no y≰x = go k
  where
  x≤y : x ≤ y
  x≤y = ZP.<⇒≤ (ZP.≰⇒> y≰x)
  go : ∀ j → x + P j (y ∷ ys) ≤ y + P j (insert x ys)
  go zero = ZP.+-monoˡ-≤ _ x≤y
  go (suc j) = ZP.≤-trans (ZP.≤-reflexive (sw x y (P j ys)))
                 (ZP.+-monoʳ-≤ y (insert-dom (suc j) x ys))
    where
    open import Data.Integer.Tactic.RingSolver using (solve-∀)
    sw : ∀ a b c → a + (b + c) ≡ b + (a + c)
    sw = solve-∀

sort-dom : ∀ k xs → P k xs ≤ P k (sort xs)
sort-dom zero xs = ZP.≤-refl
sort-dom (suc k) [] = ZP.≤-refl
sort-dom (suc k) (x ∷ xs) = ZP.≤-trans (ZP.+-monoʳ-≤ x (sort-dom k xs)) (insert-dom (suc k) x (sort xs))

⊕-dominates : ∀ k a b → P k (a ++ b) ≤ P k (a ⊕ b)
⊕-dominates k a b = sort-dom k (a ++ b)
