{-# OPTIONS --safe --without-K #-}
-- Companion cut of a crossing certificate `Works f g` (`Arithmetic.Crossing`).
--
-- Source: the `backwards` step of `Fermion.exists_rank_levelTerm_le` in
-- abc-lean/src/Lib/Combinatorics/FermionSplit.lean (rank of a term and of its
-- `Matrix.partialTranspose`), in the index conventions of `Arithmetic.CrossingRank`.
--
-- Index convention.  A quad ((i , j) , (y , z)) has rows (i , y) and columns
-- (j , z) in the first cut, as in `CrossingRank.flatten`.  The partial
-- transpose exchanges y and z:
--   partialTranspose T (i , y) (j , z) = T (i , z) (j , y).
-- The companion value q ↦ eval g (rev q) has the first-cut matrix
-- `flattenQ (eval g ∘ rev)`, which equals `partialTranspose (flatten g)`
-- (`companion-flatten`).  That matrix does not factor through the channels
-- of g.  Its partial transpose is `flatten g` (`companion-cut`), so the
-- companion obeys the channel bound of g across the other cut
-- (X⁺Y⁻ | X⁻Y⁺) (`companion-bound`).  This is a re-reading of
-- `CrossingRank.bound` g, not a bound on the first-cut rank of the companion.
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
module Arithmetic.CrossingCompanion {q : ℕ}
  {_⊕_ _⊗_ : Fin q → Fin q → Fin q} {⊖_ : Fin q → Fin q} {𝟘 𝟙 : Fin q}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (nontrivial : 𝟙 ≢ 𝟘) where

open import Algebra.Bundles using (CommutativeRing)
open import Data.Nat.Base using (_*_; _≤_)
open import Data.Fin.Base using (combine; remQuot)
open import Data.Fin.Properties using (remQuot-combine)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality using (refl; cong₂; trans; sym; subst)

import Arithmetic.CrossingRank isField inverse nontrivial as CR
open CR using (flatten; bound; channels)
open import LinearAlgebra.Elimination isField (Data.Fin.Properties._≟_) inverse using (Matrix; module Solve)
open import LinearAlgebra.RankTranspose isField inverse nontrivial using (rank-cong)
open import Arithmetic.Crossing (CommutativeRing.commutativeSemiring CR.Field)
  using (Cut; Quad; eval; rev)

private variable m n r : ℕ

-- First-cut matrix of an arbitrary quad-indexed function.
flattenQ : (Quad m n → Fin q) → Matrix (m * n) (m * n)
flattenQ {m} {n} H p b = go (remQuot {m} n p) (remQuot {m} n b)
  where go = λ a b′ → H ((proj₁ a , proj₁ b′) , proj₂ a , proj₂ b′)

partialTranspose : Matrix (m * n) (m * n) → Matrix (m * n) (m * n)
partialTranspose {m} {n} T p b = go (remQuot {m} n p) (remQuot {m} n b)
  where go = λ a b′ → T (combine (proj₁ a) (proj₂ b′)) (combine (proj₁ b′) (proj₂ a))

flatten-flattenQ : (f : Cut m n r) → ∀ p b → flatten f p b ≡ flattenQ (eval f) p b
flatten-flattenQ f p b = refl

-- Reading a flattened matrix at combined indices returns the quad value.
at-combine : (H : Quad m n → Fin q) (i j : Fin m) (y z : Fin n) →
  flattenQ H (combine i y) (combine j z) ≡ H ((i , j) , y , z)
at-combine {m} {n} H i j y z =
  cong₂ (λ a b → H ((proj₁ a , proj₁ b) , proj₂ a , proj₂ b))
    (remQuot-combine {m} {n} i y) (remQuot-combine {m} {n} j z)

-- The first-cut matrix of the companion is the partial transpose of `flatten g`.
companion-flatten : ∀ {m n r} (g : Cut m n r) → ∀ p b →
  flattenQ {m} {n} (λ x → eval g (rev x)) p b ≡ partialTranspose {m} {n} (flatten g) p b
companion-flatten {m} {n} g p b = go (remQuot {m} n p) (remQuot {m} n b)
  where
  go : ∀ (a b′ : Fin m × Fin n) → eval g (rev ((proj₁ a , proj₁ b′) , proj₂ a , proj₂ b′))
    ≡ flatten g (combine (proj₁ a) (proj₂ b′)) (combine (proj₁ b′) (proj₂ a))
  go (i , y) (j , z) = trans refl (sym (at-combine {m} {n} (eval g) i j z y))

-- The partial transpose of the companion's first-cut matrix is `flatten g`.
companion-cut : ∀ {m n r} (g : Cut m n r) → ∀ p b →
  partialTranspose {m} {n} (flattenQ {m} {n} (λ x → eval g (rev x))) p b ≡ flatten g p b
companion-cut {m} {n} g p b = go (remQuot {m} n p) (remQuot {m} n b)
  where
  go : ∀ (a b′ : Fin m × Fin n) → flattenQ (λ x → eval g (rev x)) (combine (proj₁ a) (proj₂ b′)) (combine (proj₁ b′) (proj₂ a))
    ≡ eval g ((proj₁ a , proj₁ b′) , proj₂ a , proj₂ b′)
  go (i , y) (j , z) = at-combine {m} {n} (λ x → eval g (rev x)) i j z y

-- Channel bound of g across the cut (X⁺Y⁻ | X⁻Y⁺).
companion-bound : ∀ {m n r} (g : Cut m n r) →
  Solve.rank (partialTranspose {m} {n} (flattenQ {m} {n} (λ x → eval g (rev x)))) ≤ channels g
companion-bound {m} {n} g = subst (_≤ channels g)
  (sym (rank-cong {m * n} {m * n} {partialTranspose {m} {n} (flattenQ {m} {n} (λ x → eval g (rev x)))} {flatten g} (companion-cut g)))
  (bound g)
