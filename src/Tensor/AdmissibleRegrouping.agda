{-# OPTIONS --safe --without-K #-}
-- Reordering and blocking factors for an admissible functional.
--
-- Problem.  Expanding the n-th power of S = S₀ ⊞ … ⊞ S_{m−1} gives a sum over words
-- w of products S_{w₁} ⊗ … ⊗ S_{wₙ}.  To bound F on such a term by a product of
-- bounds for the S_i, equal letters must first be made adjacent.
--
-- What `AdmissibleFunctional` lacks.  Its permutation axiom `perm` is an equation
-- between *values of F* for the two orders of a single product U ⊗ T.  Inside a longer
-- product x ⊗ (U ⊗ T) it cannot be applied, because F is not assumed to depend only on
-- the ≈-class of an argument in the second slot of ⊗: only `⊗-congˡ` is an axiom.
-- Nor is ⊗ assumed associative or unital up to ≈.  The record `Regrouping` adds the
-- weakest laws that make adjacent transpositions usable: ⊗ respects ≈ in the second
-- argument, commutes on Pow 1, and is associative and unital up to ≈ when the first
-- factor lies in Pow 1.  In a tensor algebra of Kronecker powers these hold up to a
-- permutation of coordinates.
-- The interface has no notion of restriction between tensors, so it does not give the
-- monotone functional `Tensor.FactorPermutationBound.Functional`; here equalities up to
-- ≈ replace monotonicity, and the results are equalities of F.
--
-- The proofs are those of `Tensor.AdmissibleRegrouping2` for ∼ = ≈ (`toRegrouping∼`).
--
-- Results (for a `Regrouping`).
--  * `prod-↭`      xs ↭ ys  ⇒  prod xs ≋ prod ys, where ≋ is ≈ after transporting along
--                  the equality of the gradings;
--  * `F-↭`         xs ↭ ys  ⇒  F (prod xs) ≡ F (prod ys);
--  * `F-++`        F (prod (xs ++ ys)) ≤ F (prod xs) * F (prod ys);
--  * `word-bound`  for a word w over m letters and S : Fin m → Pow 1,
--                  F (S_{w₁} ⊗ … ⊗ S_{wₖ}) ≤ ∏ᵢ F (S_i^{⊗ cᵢ}), cᵢ the number of
--                  occurrences of i in w.  The sorting permutation is
--                  `Tensor.BlockSort.sort-↭`.
-- Here S^{⊗c} is the c-fold product `prod (replicate c S)`, right-nested with a trailing
-- unit.  The step from these block values to a rate bound (F(S_i^{⊗c}) ≤ (y+ε)^c)
-- needs the block-length argument of the double-blocking method and is not covered.
open import Tensor.AdmissibleFunctional using (AdmissibleFunctional)
module Tensor.AdmissibleRegrouping (A : AdmissibleFunctional) where

open import Data.Nat.Base using (ℕ; _*_; _≤_)
open import Data.Fin.Base using (Fin)
open import Data.List.Base using (List; _++_; map; length)
open import Data.List.Relation.Binary.Permutation.Propositional using (_↭_)
open import Relation.Binary.PropositionalEquality using (_≡_)
open import Tensor.BlockSort using (blockList; counts)
import Tensor.AdmissibleRegrouping2 A as R2

open AdmissibleFunctional A

record Regrouping : Set where
  field
    ⊗-congʳ : ∀ {n m} (S : Pow n) {U U′ : Pow m} → U ≈ U′ → S ⊗ U ≈ S ⊗ U′
    comm₁   : ∀ (x y : Pow 1) → x ⊗ y ≈ y ⊗ x
    assoc₁  : ∀ (x : Pow 1) {m l} (P : Pow m) (Q : Pow l) → (x ⊗ P) ⊗ Q ≈ x ⊗ (P ⊗ Q)
    unitˡ   : ∀ {m} (P : Pow m) → unit ⊗ P ≈ P

-- The relation ≈ itself, with F-cong and ⊗-congˡ, is a Regrouping∼.
-- (In Lean/Mathlib terms: restriction of a congruence to the generating relation.)
toRegrouping∼ : Regrouping → R2.Regrouping∼
toRegrouping∼ Rg = record
  { _∼_ = _≈_ ; ∼-equiv = ≈-equiv ; ≈⇒∼ = λ p → p ; F-∼ = F-cong
  ; ⊗-congˡ∼ = ⊗-congˡ ; ⊗-congʳ∼ = ⊗-congʳ ; comm₁ = comm₁ ; assoc₁ = assoc₁ ; unitˡ = unitˡ }
  where open Regrouping Rg

module _ (Rg : Regrouping) where
  private R = toRegrouping∼ Rg

  -- ≈ across gradings: equal after transport along the equality of the degrees.
  infix 4 _≋_
  _≋_ : ∀ {n m} → Pow n → Pow m → Set
  _≋_ = R2._≋_ R

  ≈→≋ : ∀ {n} {S T : Pow n} → S ≈ T → S ≋ T
  ≈→≋ = R2.∼→≋ R

  ≋-trans : ∀ {n m l} {S : Pow n} {T : Pow m} {U : Pow l} → S ≋ T → T ≋ U → S ≋ U
  ≋-trans = R2.≋-trans R

  ≋-congʳ : ∀ {n m l} (S : Pow n) {U : Pow m} {U′ : Pow l} → U ≋ U′ → S ⊗ U ≋ S ⊗ U′
  ≋-congʳ = R2.≋-congʳ R

  F-≋ : ∀ {n m} {S : Pow n} {T : Pow m} → S ≋ T → F S ≡ F T
  F-≋ = R2.F-≋ R

  swap-front : ∀ (x y : Pow 1) {m} (z : Pow m) → x ⊗ (y ⊗ z) ≈ y ⊗ (x ⊗ z)
  swap-front = R2.swap-front R

  -- Right-nested product of a list of one-leg-degree factors.
  prod : (xs : List (Pow 1)) → Pow (length xs)
  prod = R2.prod R

  prod-↭ : ∀ {xs ys} → xs ↭ ys → prod xs ≋ prod ys
  prod-↭ = R2.prod-↭ R

  F-↭ : ∀ {xs ys} → xs ↭ ys → F (prod xs) ≡ F (prod ys)
  F-↭ = R2.F-↭ R

  prod-++ : ∀ xs ys → prod xs ⊗ prod ys ≋ prod (xs ++ ys)
  prod-++ = R2.prod-++ R

  F-++ : ∀ xs ys → F (prod (xs ++ ys)) ≤ F (prod xs) * F (prod ys)
  F-++ = R2.F-++ R

  -- ∏ᵢ F(S_i^{⊗ cᵢ})
  blocks : ∀ {m} → (Fin m → Pow 1) → (Fin m → ℕ) → ℕ
  blocks = R2.blocks R

  block-list-bound : ∀ {m} (S : Fin m → Pow 1) (c : Fin m → ℕ) →
    F (prod (blockList S c)) ≤ blocks S c
  block-list-bound = R2.block-list-bound R

  -- The term of a word is bounded by the product of its block values.
  word-bound : ∀ {m} (S : Fin m → Pow 1) (w : List (Fin m)) →
    F (prod (map S w)) ≤ blocks S (counts w)
  word-bound = R2.word-bound R
