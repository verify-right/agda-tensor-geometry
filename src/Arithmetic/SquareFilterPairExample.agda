{-# OPTIONS --safe --without-K #-}
-- Computed instance of `Arithmetic.SquareFilterPair`, reusing the ℚ fixture of
-- `Arithmetic.SquareFilterExponentExample` (nodes 0, …, 4, n = 1, centre row 2).
--
-- Diagonal (a, a′) uses labels h = 1, v₁ = 0, v₂ = 0, g = 1 (g + v₁ = h + v₂, survives).
-- Diagonal (b, b′) uses labels k = 1, u₁ = 0, u₂ = 0, g′ = 1 (also survives), so the paired product is 1.
-- Replacing g′ = 1 by g′ = 0 breaks the second equation, so the paired product vanishes.
module Arithmetic.SquareFilterPairExample where

open import Data.Nat.Base using (ℕ; suc)
open import Data.Nat.Properties using (_≤?_)
open import Data.List.Base using (List; _∷_; [])
open import Data.Fin.Base using (Fin; zero; suc)
open import Relation.Nullary.Decidable using (from-yes)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Data.Rational.Base as ℚ using (ℚ; 0ℚ; 1ℚ; _/_)
open import Data.Integer.Base using (+_)
open import Data.Rational.Properties using (+-*-commutativeRing)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.Product.Base using (_,_)
open import Polynomial.UnitNodeVanishing +-*-commutativeRing using (Sep; sep-nil; sep-cons)
open import Arithmetic.SquareFilterPair

nodes : List ℚ
nodes = + 0 / 1 ∷ + 1 / 1 ∷ + 2 / 1 ∷ + 3 / 1 ∷ + 4 / 1 ∷ []

private
  inv : ℕ → ℚ
  inv k = + 1 / suc k

sep : Sep nodes
sep = sep-cons ((inv 0 , refl) ∷ (inv 1 , refl) ∷ (inv 2 , refl) ∷ (inv 3 , refl) ∷ [])
     (sep-cons ((inv 0 , refl) ∷ (inv 1 , refl) ∷ (inv 2 , refl) ∷ [])
     (sep-cons ((inv 0 , refl) ∷ (inv 1 , refl) ∷ [])
     (sep-cons ((inv 0 , refl) ∷ [])
     (sep-cons [] sep-nil))))

centre : Fin 5
centre = suc (suc zero)

open Pair.Both +-*-commutativeRing nodes sep 1 centre refl (from-yes (5 ≤? 5)) using (paired; paired-survives; paired-vanishes-right)

-- Both diagonal equations hold: the paired product is 1.
pair-keeps : paired 1 0 0 1 1 0 0 1 ≡ 1ℚ
pair-keeps = paired-survives (from-yes (1 ≤? 1)) (from-yes (0 ≤? 1)) (from-yes (0 ≤? 1)) (from-yes (1 ≤? 1)) refl
                              (from-yes (1 ≤? 1)) (from-yes (0 ≤? 1)) (from-yes (0 ≤? 1)) (from-yes (1 ≤? 1)) refl

-- The second diagonal equation fails (g′ = 0, so g′ + u₁ = 0 ≠ 1 = k + u₂): the paired product vanishes.
pair-removes : paired 1 0 0 1 1 0 0 0 ≡ 0ℚ
pair-removes = paired-vanishes-right (from-yes (1 ≤? 1)) (from-yes (0 ≤? 1)) (from-yes (0 ≤? 1)) (from-yes (1 ≤? 1))
                                      (from-yes (1 ≤? 1)) (from-yes (0 ≤? 1)) (from-yes (0 ≤? 1)) (from-yes (0 ≤? 1)) (λ ())

-- The same values obtained by normalization.
pair-keeps-computed : paired 1 0 0 1 1 0 0 1 ≡ 1ℚ
pair-keeps-computed = refl

pair-removes-computed : paired 1 0 0 1 1 0 0 0 ≡ 0ℚ
pair-removes-computed = refl
