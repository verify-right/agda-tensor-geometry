{-# OPTIONS --safe --without-K #-}
-- T9, unique-minimum criterion for a finite sum: if one term a has exponent e and every other term has a strictly
-- higher exponent, wherever a sits in the list, the sum has exponent e (`unique-minimum`). The proof moves a to the
-- front (the sum is commutative) and applies `ValuationSum.sum-higher`.
open import Data.Nat.Base using (ℕ)
module Arithmetic.ValuationUniqueMinimum (q : ℕ) where

open import Data.Nat.Base using (ℕ; zero; suc; _+_)
import Data.Nat.Properties as NP
open import Data.List.Base using (List; []; _∷_; _++_)
open import Data.Product.Base using (Σ; _,_)
open import Data.List.Relation.Unary.All using (All)
open import Data.List.Relation.Unary.All.Properties using (++⁺)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong)
open import NumberTheory.Valuation q using (Factorization; exponent)
open import Arithmetic.ValuationSum q using (Higher; total; sum-higher; cast; exponent-cast)

total-++ : ∀ xs ys → total (xs ++ ys) ≡ total xs + total ys
total-++ [] ys = refl
total-++ (x ∷ xs) ys = trans (cong (x +_) (total-++ xs ys)) (sym (NP.+-assoc x (total xs) (total ys)))

-- total (before ++ a ∷ after) = a + total (before ++ after).
move-front : ∀ a before after → total (before ++ a ∷ after) ≡ a + total (before ++ after)
move-front a before after = trans (total-++ before (a ∷ after))
  (trans (sym (NP.+-assoc (total before) a (total after)))
    (trans (cong (_+ total after) (NP.+-comm (total before) a))
      (trans (NP.+-assoc a (total before) (total after)) (cong (a +_) (sym (total-++ before after))))))

unique-minimum : ∀ before after {a} (F : Factorization a) → All (Higher (exponent F)) before → All (Higher (exponent F)) after →
  Σ (Factorization (total (before ++ a ∷ after))) (λ G → exponent G ≡ exponent F)
unique-minimum before after {a} F hb ha with sum-higher (before ++ after) F (++⁺ hb ha)
... | G , eG = cast (sym (move-front a before after)) G , trans (exponent-cast (sym (move-front a before after)) G) eG
