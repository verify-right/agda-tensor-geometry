{-# OPTIONS --safe --without-K #-}
-- Computations for `Arithmetic.WordMass` over ℕ with x = 2, y = 3, checked by `refl`.
module Arithmetic.WordMassExample where

open import Data.Nat.Base using (ℕ; _+_; _*_)
open import Data.Nat.Properties using (+-*-commutativeSemiring)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Bool.Base using (true; false)
open import Data.Vec.Base using ([]; _∷_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Arithmetic.WordMass +-*-commutativeSemiring using (mass; degree-term)
open import Algebra.Properties.CommutativeSemiring.Binomial +-*-commutativeSemiring using (binomialTerm)

-- The four words of length 2 and their masses (x = 2 at a true letter, y = 3 at a false one).
mass-TT : mass 2 3 (true ∷ true ∷ []) ≡ 4
mass-TT = refl

mass-TF : mass 2 3 (true ∷ false ∷ []) ≡ 6
mass-TF = refl

mass-FT : mass 2 3 (false ∷ true ∷ []) ≡ 6
mass-FT = refl

mass-FF : mass 2 3 (false ∷ false ∷ []) ≡ 9
mass-FF = refl

-- The degree-1 group {TF, FT} sums to the k = 1 binomial term (2 C 1) * (2^1 * 3^1) = 12.
degree-1-term : binomialTerm 2 3 2 (suc zero) ≡ 12
degree-1-term = refl

-- `degree-term` identifies that sum with the group of word masses directly.
_ : mass 2 3 (true ∷ false ∷ []) + mass 2 3 (false ∷ true ∷ []) ≡ 12
_ = refl
