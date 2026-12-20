{-# OPTIONS --safe --without-K #-}
-- Splitting a correction budget into three tags.
--
-- A correction list pairs each positive width with a tag, one of `ordinary`, `high` or `low`.
-- The total width (the sum of all widths, ignoring tags) splits exactly into the sum of the
-- widths carrying each tag (`total-split`). Since every width is positive, the number of items
-- is at most the total width (`length-≤-total`, the standard "a sum of n positive naturals is at
-- least n" bound). Combining two per-tag bounds `high-sum ≤ a` and `low-sum ≤ a` gives
-- `high-sum + low-sum ≤ 2 * a` (`high+low-≤-2*a`).
--
-- "Width" here is the ℕ magnitude recorded with each item; "length" is the number of items in
-- the list. `length-≤-total` is the only lemma relating the two, and only because positivity of
-- every width is assumed.
--
-- This is elementary list combinatorics, stated to support a correction-budget accounting split
-- across three tags; it is not a port of a specific external theorem.
module Arithmetic.CorrectionWidth where

open import Data.Nat.Base using (ℕ; zero; suc; _+_; _*_; _≤_; _<_; z<s)
import Data.Nat.Properties as NP
open import Data.Nat.Solver using (module +-*-Solver)
open import Data.List.Base using (List; []; _∷_; length)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.Product.Base using (_×_; _,_; proj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong; trans; sym)

-- The three correction tags.
data Tag : Set where
  ordinary high low : Tag

-- A tagged width item: a category together with its magnitude.
Item : Set
Item = Tag × ℕ

-- Every item in the list carries a positive width.
Positive : List Item → Set
Positive = All (λ it → 0 < proj₂ it)

-- Per-tag sums: the sum of the widths carrying the matching tag.
ordinary-sum high-sum low-sum : List Item → ℕ
ordinary-sum []                   = 0
ordinary-sum ((ordinary , w) ∷ xs) = w + ordinary-sum xs
ordinary-sum ((high     , w) ∷ xs) = ordinary-sum xs
ordinary-sum ((low      , w) ∷ xs) = ordinary-sum xs

high-sum []                   = 0
high-sum ((ordinary , w) ∷ xs) = high-sum xs
high-sum ((high     , w) ∷ xs) = w + high-sum xs
high-sum ((low      , w) ∷ xs) = high-sum xs

low-sum []                   = 0
low-sum ((ordinary , w) ∷ xs) = low-sum xs
low-sum ((high     , w) ∷ xs) = low-sum xs
low-sum ((low      , w) ∷ xs) = w + low-sum xs

-- The total width: the sum of all widths, regardless of tag.
total : List Item → ℕ
total []           = 0
total ((_ , w) ∷ xs) = w + total xs

private
  open +-*-Solver

  -- w + (o + h + l) ≡ (w + o) + h + l.
  shift-ordinary : ∀ w o h l → w + (o + h + l) ≡ (w + o) + h + l
  shift-ordinary = solve 4 (λ w o h l → w :+ (o :+ h :+ l) := (w :+ o) :+ h :+ l) refl

  -- w + (o + h + l) ≡ o + (w + h) + l.
  shift-high : ∀ w o h l → w + (o + h + l) ≡ o + (w + h) + l
  shift-high = solve 4 (λ w o h l → w :+ (o :+ h :+ l) := o :+ (w :+ h) :+ l) refl

  -- w + (o + h + l) ≡ o + h + (w + l).
  shift-low : ∀ w o h l → w + (o + h + l) ≡ o + h + (w + l)
  shift-low = solve 4 (λ w o h l → w :+ (o :+ h :+ l) := o :+ h :+ (w :+ l)) refl

-- The total width splits exactly into the sum of the three per-tag sums.
total-split : ∀ xs → total xs ≡ ordinary-sum xs + high-sum xs + low-sum xs
total-split []                    = refl
total-split ((ordinary , w) ∷ xs) =
  trans (cong (w +_) (total-split xs)) (shift-ordinary w (ordinary-sum xs) (high-sum xs) (low-sum xs))
total-split ((high , w) ∷ xs) =
  trans (cong (w +_) (total-split xs)) (shift-high w (ordinary-sum xs) (high-sum xs) (low-sum xs))
total-split ((low , w) ∷ xs) =
  trans (cong (w +_) (total-split xs)) (shift-low w (ordinary-sum xs) (high-sum xs) (low-sum xs))

-- A sum of positive widths is at least the number of items summed: the standard
-- "sum of n positive naturals is at least n" bound.
length-≤-total : ∀ {xs} → Positive xs → length xs ≤ total xs
length-≤-total []            = NP.≤-refl
length-≤-total (pos ∷ posxs) = NP.+-mono-≤ pos (length-≤-total posxs)

-- 2 * a ≡ a + a.
2*a≡a+a : ∀ a → 2 * a ≡ a + a
2*a≡a+a a = cong (a +_) (NP.+-identityʳ a)

-- If both per-tag sums are bounded by a, their combination is bounded by 2a.
high+low-≤-2*a : ∀ {xs a} → high-sum xs ≤ a → low-sum xs ≤ a → high-sum xs + low-sum xs ≤ 2 * a
high+low-≤-2*a {xs} {a} h≤a l≤a = NP.≤-trans (NP.+-mono-≤ h≤a l≤a) (NP.≤-reflexive (sym (2*a≡a+a a)))
