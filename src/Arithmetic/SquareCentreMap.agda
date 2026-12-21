{-# OPTIONS --safe --without-K #-}
-- The centre leg of one square, as a 1 × (L · L) matrix of polynomials.
--
-- A column is a pair of node positions. combine writes the pair with the
-- outer index first, and remQuot reads it back. The single output entry at
-- positions (i, j) is the centre polynomial
--   Σ_{g,g′} c⁻¹(g,g′) · (node i)^g · (node j)^{g′} · ε^{g² + g′²},
-- summed over Fin q. That sum is SquareCentrePolynomial.Centre.centrePoly.
-- Its weight lies on Fin q × Fin q. A weight given on ℕ × ℕ is read at
-- those labels by toℕ, both in the entry and in the supplied inverse.
-- The node values are an arbitrary map Fin L → R. The rational list of
-- length 4n + 1 is one such map, not an argument of this module.
--
-- decoded is that column formula. entry-bound is the vanishing
-- Lt (suc (maxDegree q)), taken from Centre.degree-bound. This is the
-- leg map, not its contraction against the source.
--
-- Eto, Theorem 7.8, the centre map O.
-- https://hexagonmath.org/pdf/2612.04265v1#page=33
-- The polynomial is Lang, Algebra, GTM 211, Chapter IV, §1, as in
-- Arithmetic.SquareCentrePolynomial.
open import Algebra.Bundles using (CommutativeRing)
module Arithmetic.SquareCentreMap {c ℓ} (R : CommutativeRing c ℓ) where

open CommutativeRing R using (Carrier)
open import Data.Fin.Base using (Fin; toℕ; combine; remQuot)
open import Data.Fin.Properties using (remQuot-combine)
open import Data.Nat.Base using (ℕ; suc; _*_)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; cong)
open import Polynomial.ListRing R using (Poly; polyRing)
open import Polynomial.UnitNodeVanishing R using (Lt)
open import Matrix.Base (CommutativeRing.semiring polyRing) using (Matrix)
open import Arithmetic.SquareWeights R using (Weight; entry; inverse; *-inverse)
open import Arithmetic.SquareCentrePolynomial R using (maxDegree; module Centre)

-- Read both weight functions on Fin q by sending a label to its value in ℕ.
restrict : ∀ {q} → Weight (ℕ × ℕ) → Weight (Fin q × Fin q)
restrict w = record
  { entry     = λ (g , g′) → entry w (toℕ g , toℕ g′)
  ; inverse   = λ (g , g′) → inverse w (toℕ g , toℕ g′)
  ; *-inverse = λ (g , g′) → *-inverse w (toℕ g , toℕ g′)
  }

-- w is the finite weight. node i and node j are the two node values.
module Leg {q L : ℕ} (w : Weight (Fin q × Fin q)) (node : Fin L → Carrier) where

  -- The centre polynomial at node positions i and j.
  at : Fin L → Fin L → Poly
  at i j = Centre.centrePoly w (node i) (node j)

  -- One output row. Column t decodes as the pair remQuot t.
  O : Matrix 1 (L * L)
  O _ t = at (proj₁ (remQuot {L} L t)) (proj₂ (remQuot {L} L t))

  decoded : ∀ r i j →
    O r (combine i j) ≡ Centre.centrePoly w (node i) (node j)
  decoded _ i j =
    cong (λ p → at (proj₁ p) (proj₂ p)) (remQuot-combine {L} {L} i j)

  at-bound : ∀ i j → Lt (suc (maxDegree q)) (at i j)
  at-bound i j = Centre.degree-bound w (node i) (node j)

  entry-bound : ∀ r t → Lt (suc (maxDegree q)) (O r t)
  entry-bound _ t = at-bound (proj₁ p) (proj₂ p)
    where p = remQuot {L} L t
