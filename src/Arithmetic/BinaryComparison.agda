{-# OPTIONS --safe --without-K #-}
-- A type certificate for (2 X^u)^(2n) against (X^v + X^w)^(2n).
module Arithmetic.BinaryComparison where

open import Arithmetic.MonomialCone
open import Arithmetic.MonomialDuality
open import Arithmetic.MonomialPowers
open import Arithmetic.BalancedBinaryType using (balanced)
open import Probability.FixedWeight using (choose)
open import Data.Nat.Base using (ℕ; suc; _+_; _*_; _^_; _≤_)
open import Data.List.Base using (List)
open import Data.Product.Base using (∃; _,_; _×_)
open import Relation.Binary.PropositionalEquality using (cong; trans; sym; subst₂)

private variable d : ℕ

TypeBound : List (Rule d) → Word d → Word d → Word d → Word d → ℕ → Set
TypeBound S u v w c n =
  Le S (c ∙ power (n + n) u) (c ∙ (power n v ∙ power n w)) ×
  2 ^ (n + n) ≤ suc (n + n) * choose (n + n) n

binary : ∀ {S : List (Rule d)} (u v w : Word d) →
  Universal S (u ∙ u) (v ∙ w) →
  ∃ λ k → ∃ λ c → ∀ m → TypeBound S u v w c (m * suc k)
binary {S = S} u v w h with complete {S = S} {u ∙ u} {v ∙ w} h
... | k , c , p = k , c , proof
  where
  proof : ∀ m → TypeBound S u v w c (m * suc k)
  proof m = subst₂ (Le S)
    (cong (c ∙_) (trans (nested m (suc k) (u ∙ u))
      (trans (distribute n u u) (sym (power-add n n u)))))
    (cong (c ∙_) (trans (nested m (suc k) (v ∙ w)) (distribute n v w)))
    (raise {w = c} {power (suc k) (u ∙ u)} {power (suc k) (v ∙ w)} p m) , balanced n
    where n = m * suc k
