{-# OPTIONS --safe --without-K #-}
-- Rational inputs for one square in Eto, Theorem 7.8.
--
-- q = suc n. The nodes are the list 1, …, 4n+1 from SquareNodeWeights.
-- That list has length 4n+1, it is unit-separated, and the centre index
-- is 2n. Instance n is SquareFilterPair.Pair.Both on this list. The
-- list is not rebuilt.
--
-- C is a matrix on Fin q of nonzero rationals. The reciprocal of a row
-- is the inverse carried by its SquareWeightUnits weight, so it is
-- 1 divided by the entry. The product of an entry and that reciprocal
-- is 1ℚ by Data.Rational.Properties.*-inverseʳ. SquareFiniteWeight.weight
-- extends the pair to a Weight (ℕ × ℕ). On the square the two functions
-- agree with C and the reciprocal. Outside the square both are 1ℚ.
-- The inverse equation is the *-inverse field of that weight. No new
-- inverse is constructed.
--
-- This instantiates the node list and the finite weight. It does not
-- prove the five-leg identity.
--
-- T. Eto, *The Integers We Thought We Knew*, v1, Theorem 7.8,
-- pp. 33–34, https://hexagonmath.org/pdf/2612.04265v1#page=33 .
module Arithmetic.SquareRationalInputs where

open import Data.Fin.Base using (Fin; toℕ)
open import Data.List.Base using (List; length; lookup)
open import Data.Nat.Base using (ℕ; suc; _<_) renaming (_*_ to _ℕ*_; _+_ to _ℕ+_)
open import Data.Product.Base using (_×_; _,_)
open import Data.Rational.Base using (ℚ; 0ℚ; 1ℚ; _*_; ≢-nonZero)
open import Data.Rational.Properties using (+-*-commutativeRing; *-inverseʳ)
open import Data.Sum.Base using (_⊎_)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
open import Relation.Nullary.Negation.Core using (¬_)
open import Polynomial.UnitNodeVanishing +-*-commutativeRing using (Sep)
open import Arithmetic.SquareWeights +-*-commutativeRing
  using (Weight; entry; inverse; *-inverse)
import Arithmetic.SquareFiniteWeight +-*-commutativeRing as Finite
import Arithmetic.SquareWeightUnits as Units
open import Arithmetic.SquareNodeWeights
  using ( square-nodes; square-nodes-length; square-sep
        ; square-centre; square-centre≡; square-nodes-bound
        ; module Instance)

------------------------------------------------------------------------
-- The node list 1, …, 4n+1, its length, separation and centre.

nodes : ℕ → List ℚ
nodes = square-nodes

nodes-length : ∀ n → length (nodes n) ≡ 4 ℕ* n ℕ+ 1
nodes-length = square-nodes-length

nodes-sep : ∀ n → Sep (nodes n)
nodes-sep = square-sep

nodes-centre : ∀ n → Fin (length (nodes n))
nodes-centre = square-centre

nodes-centre≡ : ∀ n → toℕ (nodes-centre n) ≡ 2 ℕ* n
nodes-centre≡ = square-centre≡

nodes-enough : ∀ n → 4 ℕ* n < length (nodes n)
nodes-enough = square-nodes-bound

------------------------------------------------------------------------
-- q = suc n. The same n fixes the nodes and the matrix size.

module Inputs (n : ℕ) (C : Fin (suc n) → Fin (suc n) → ℚ)
              (nz : ∀ i j → C i j ≢ 0ℚ) where

  q : ℕ
  q = suc n

  as : List ℚ
  as = nodes n

  sep : Sep as
  sep = nodes-sep n

  centre : Fin (length as)
  centre = nodes-centre n

  centre≡ : toℕ centre ≡ 2 ℕ* n
  centre≡ = nodes-centre≡ n

  enough : 4 ℕ* n < length as
  enough = nodes-enough n

  length≡ : length as ≡ 4 ℕ* n ℕ+ 1
  length≡ = nodes-length n

  -- The rational at a node index.
  value : Fin (length as) → ℚ
  value = lookup as

  -- Pair.Both on this list. The five-leg identity is not proved.
  open Instance n public
    using (paired; paired-survives; paired-vanishes-left; paired-vanishes-right)

  -- Reciprocal of one row. SquareWeightUnits.weight uses 1/_ and *-inverseʳ.
  private
    row : Fin q → Weight (Fin q)
    row i = Units.weight (C i) (nz i)

  reciprocal : Fin q → Fin q → ℚ
  reciprocal i j = inverse (row i) j

  -- Cᵢⱼ · (1/Cᵢⱼ) ≡ 1ℚ.
  reciprocal-law : ∀ i j → C i j * reciprocal i j ≡ 1ℚ
  reciprocal-law i j = *-inverseʳ (C i j) {{≢-nonZero (nz i j)}}

  w : Weight (ℕ × ℕ)
  w = Finite.weight C reciprocal reciprocal-law

  -- On the square the weight is C, and its inverse is the reciprocal.
  entry-agrees : ∀ i j → entry w (toℕ i , toℕ j) ≡ C i j
  entry-agrees = Finite.entry-agrees C reciprocal reciprocal-law

  inverse-agrees : ∀ i j → inverse w (toℕ i , toℕ j) ≡ reciprocal i j
  inverse-agrees = Finite.inverse-agrees C reciprocal reciprocal-law

  -- A coordinate that is not strictly below q lies outside the square.
  outside-entry : ∀ x y → ¬ (x < q) ⊎ ¬ (y < q) → entry w (x , y) ≡ 1ℚ
  outside-entry = Finite.outside-entry C reciprocal reciprocal-law

  outside-inverse : ∀ x y → ¬ (x < q) ⊎ ¬ (y < q) → inverse w (x , y) ≡ 1ℚ
  outside-inverse = Finite.outside-inverse C reciprocal reciprocal-law

  -- The inverse equation is the one stored by SquareFiniteWeight.
  inverse-equation : ∀ x y → entry w (x , y) * inverse w (x , y) ≡ 1ℚ
  inverse-equation x y = *-inverse w (x , y)
