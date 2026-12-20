{-# OPTIONS --safe --without-K #-}

-- Executable check for Arithmetic.WordMismatch: two distinct 3-mode
-- occupation words, and their mismatching position.
module Arithmetic.WordMismatchExample where

open import Data.Nat.Base using (zero; suc)
open import Data.Bool.Base using (true; false)
open import Data.Fin.Base using (zero; suc)
open import Data.Vec.Base using (_∷_; []; lookup)
open import Data.Product.Base using (_,_; proj₁)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; _≢_)

open import Arithmetic.FermionBasis using (State)
open import Arithmetic.WordMismatch using (mismatch)

word1 word2 : State 3
word1 = true ∷ false ∷ true ∷ []
word2 = true ∷ true ∷ true ∷ []

word1≢word2 : word1 ≢ word2
word1≢word2 ()

-- The two words agree at mode 0 and mode 2, and disagree at mode 1;
-- `mismatch` computes exactly that position.
_ : proj₁ (mismatch word1 word2 word1≢word2) ≡ suc zero
_ = refl
