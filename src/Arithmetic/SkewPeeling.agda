{-# OPTIONS --safe --without-K #-}
-- Counting skew tableaux by their first box.
--
-- `Arithmetic.SkewTableaux.cntSkew` counts the paths ν = ρ⁰ ⊂ … ⊂ ρⁿ = σ by the last step: it removes a corner of the outer
-- shape σ.  This module proves the recursion by the first step, which adds a box to the inner shape ν:
--
--   #SSYT_{n+1}(σ/ν)  =  Σ_{j : ν + e_j is a partition}  #SSYT_n(σ/(ν + e_j))          (`peel-first`).
--
-- The sum runs over the rows j, not over all intermediate shapes.  The proof is by induction on n:
--   * n = 0: for each row j, σ has a corner in row j with σ − e_j = ν if and only if ν + e_j is a partition equal to σ;
--   * n + 1: remove the last box, use the induction hypothesis for the first box, and exchange the two finite sums.
--
-- `inc ν j` is ν + e_j.  A box added to a partition is a corner of the result (`corner-inc`), and `inc`, `dec` are inverse to
-- each other at a corner (`dec-inc`, `inc-dec`).  A path whose end σ is inside k^a starts inside k^a, so the count is 0 for any
-- other start (`cntSkew-outside`).
--
-- Reference: R. P. Stanley, Enumerative Combinatorics, vol. 2, Cambridge Univ. Press 1999, §7.10.

module Arithmetic.SkewPeeling where

open import Data.Nat.Base using (ℕ; zero; suc)
import Data.Nat.Properties as ℕₚ
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Vec.Base using (Vec; []; _∷_)
open import Data.Vec.Relation.Unary.Linked using ([-]; _∷_)
open import Relation.Nullary using (Dec; yes; no; ¬_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong; sym; trans; subst)
open import Algebra.Properties.Semiring.Sum ℕₚ.+-*-semiring using (∑-comm) renaming (sum to ∑)
open import Arithmetic.YoungDiagram
open import Arithmetic.SkewTableaux using (cntSkew; cntSkew-term)
open import Arithmetic.PartitionSum using (_≟ᵛ_; ∑≗; ∑-zero; one-if-no; one-if-cong)
open import Arithmetic.PathCutting using (decr?; dec-inside)
open import Arithmetic.PrefixLaw using (Inside)
open import Arithmetic.AitkenFormula using (decr-tail)

private variable
  a k : ℕ

------------------------------------------------------------------------
-- Adding a box

inc : Vec ℕ a → Fin a → Vec ℕ a
inc (x ∷ v) zero    = suc x ∷ v
inc (x ∷ v) (suc j) = x ∷ inc v j

dec-inc : ∀ (v : Vec ℕ a) j → dec (inc v j) j ≡ v
dec-inc (x ∷ v) zero    = refl
dec-inc (x ∷ v) (suc j) = cong (x ∷_) (dec-inc v j)

inc-dec : ∀ {v : Vec ℕ a} {j} → Corner v j → inc (dec v j) j ≡ v
inc-dec here-last         = refl
inc-dec (here _)          = refl
inc-dec {v = x ∷ _} (there c) = cong (x ∷_) (inc-dec c)

corner-inc : ∀ (v : Vec ℕ a) j → Decreasing v → Decreasing (inc v j) → Corner (inc v j) j
corner-inc (x ∷ [])    zero    _       _  = here-last
corner-inc (x ∷ y ∷ v) zero    (h ∷ _) _  = here h
corner-inc (x ∷ v)     (suc j) d       d⁺ = there (corner-inc v j (decr-tail d) (decr-tail d⁺))

------------------------------------------------------------------------
-- The recursion by the first box

-- The term of row j: 0 when ν + e_j is not a partition.
first-term : ∀ n (ν σ : Partition a) j → Dec (Decreasing (inc (rows ν) j)) → ℕ
first-term n ν σ j (yes d) = cntSkew n (inc (rows ν) j , d) σ
first-term n ν σ j (no _)  = 0

private
  -- One box: the last box and the first box are the same, row by row.
  one-box : ∀ (ν σ : Partition a) j (c? : Dec (Corner (rows σ) j)) (d? : Dec (Decreasing (inc (rows ν) j))) →
    cntSkew-term 0 ν σ j c? ≡ first-term 0 ν σ j d?
  one-box ν σ j (yes c) (yes d) =
    one-if-cong (rows ν ≟ᵛ dec (rows σ) j) (inc (rows ν) j ≟ᵛ rows σ)
      (λ e → trans (cong (λ v → inc v j) e) (inc-dec c))
      (λ e → trans (sym (dec-inc (rows ν) j)) (cong (λ v → dec v j) e))
  one-box ν σ j (yes c) (no ¬d) =
    one-if-no (rows ν ≟ᵛ dec (rows σ) j)
      (λ e → ¬d (subst Decreasing (sym (trans (cong (λ v → inc v j) e) (inc-dec c))) (decr σ)))
  one-box ν σ j (no ¬c) (yes d) =
    sym (one-if-no (inc (rows ν) j ≟ᵛ rows σ)
      (λ e → ¬c (subst (λ v → Corner v j) e (corner-inc (rows ν) j (decr ν) d))))
  one-box ν σ j (no _)  (no _)  = refl

  -- First box in row j, last box in row i.
  both-term : ∀ n (ν σ : Partition a) i → Dec (Corner (rows σ) i) → ∀ j → Dec (Decreasing (inc (rows ν) j)) → ℕ
  both-term n ν σ i (yes c) j d? = first-term n ν (remove σ c) j d?
  both-term n ν σ i (no _)  j d? = 0

  -- Summing over the last box gives the term of the first box.
  sum-last : ∀ n (ν σ : Partition a) j (d? : Dec (Decreasing (inc (rows ν) j))) →
    ∑ (λ i → both-term n ν σ i (corner? (rows σ) i) j d?) ≡ first-term (suc n) ν σ j d?
  sum-last n ν σ j (yes d) = ∑≗ _ _ (λ i → go i (corner? (rows σ) i))
    where
      go : ∀ i (c? : Dec (Corner (rows σ) i)) →
        both-term n ν σ i c? j (yes d) ≡ cntSkew-term n (inc (rows ν) j , d) σ i c?
      go i (yes _) = refl
      go i (no _)  = refl
  sum-last n ν σ j (no ¬d) = ∑-zero _ (λ i → go i (corner? (rows σ) i))
    where
      go : ∀ i (c? : Dec (Corner (rows σ) i)) → both-term n ν σ i c? j (no ¬d) ≡ 0
      go i (yes _) = refl
      go i (no _)  = refl

-- #SSYT_{n+1}(σ/ν) = Σ_j #SSYT_n(σ/(ν + e_j))
peel-first : ∀ n (ν σ : Partition a) →
  cntSkew (suc n) ν σ ≡ ∑ (λ j → first-term n ν σ j (decr? (inc (rows ν) j)))
peel-first zero    ν σ = ∑≗ _ _ (λ j → one-box ν σ j (corner? (rows σ) j) (decr? (inc (rows ν) j)))
peel-first {a} (suc n) ν σ =
  trans (∑≗ _ _ (λ i → sum-first i (corner? (rows σ) i)))
    (trans (∑-comm (λ (i j : Fin a) → both-term n ν σ i (corner? (rows σ) i) j (decr? (inc (rows ν) j))))
           (∑≗ _ _ (λ j → sum-last n ν σ j (decr? (inc (rows ν) j)))))
  where
    sum-first : ∀ i (c? : Dec (Corner (rows σ) i)) →
      cntSkew-term (suc n) ν σ i c? ≡ ∑ (λ j → both-term n ν σ i c? j (decr? (inc (rows ν) j)))
    sum-first i (yes c) = peel-first n ν (remove σ c)
    sum-first i (no _)  = sym (∑-zero (λ (j : Fin a) → 0) (λ _ → refl))

------------------------------------------------------------------------
-- No path starts outside the rectangle and ends inside it

cntSkew-outside : ∀ n (ν σ : Partition a) → Inside k (rows σ) → ¬ Inside k (rows ν) → cntSkew n ν σ ≡ 0
cntSkew-outside zero    ν σ ins out = one-if-no (rows ν ≟ᵛ rows σ) (λ e → out (subst (Inside _) (sym e) ins))
cntSkew-outside (suc n) ν σ ins out = ∑-zero _ (λ i → go i (corner? (rows σ) i))
  where
    go : ∀ i (c? : Dec (Corner (rows σ) i)) → cntSkew-term n ν σ i c? ≡ 0
    go i (yes c) = cntSkew-outside n ν (remove σ c) (dec-inside c ins) out
    go i (no _)  = refl
