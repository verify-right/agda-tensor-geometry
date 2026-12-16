{-# OPTIONS --safe --without-K #-}
-- Why connectedness is a precondition of selector grouping (followup §1.1): two isolated sites, each with two identical
-- scalar branches of weight 1.  One shared selector (the sites are joined) contributes 2; independent selectors contribute 2·2 = 4.
module Arithmetic.WireRewriteExamples where

open import Data.Nat.Base using (ℕ; _+_; _*_)
open import Data.Fin.Base using (Fin; zero; suc)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

-- Σ over a branch index in Fin 2 (explicit, to keep the example executable).
sum2 : (Fin 2 → ℕ) → ℕ
sum2 f = f zero + f (suc zero)

branch : Fin 2 → ℕ
branch _ = 1

shared : ℕ
shared = sum2 (λ s → branch s * branch s)

independent : ℕ
independent = sum2 (λ s → branch s) * sum2 (λ t → branch t)

shared≡2 : shared ≡ 2
shared≡2 = refl

independent≡4 : independent ≡ 4
independent≡4 = refl
