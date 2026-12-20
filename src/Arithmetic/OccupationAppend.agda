{-# OPTIONS --safe --without-K #-}
module Arithmetic.OccupationAppend where

-- Exterior degree and doubled energy of a concatenated occupation state.
--
-- A state x ++ y occupies the modes of x at positions 0, ..., m-1 and the
-- modes of y at positions m, ..., m+n-1. Degree counts occupied modes, so
-- it is additive. Doubled energy weighs an occupied mode at position q by
-- 2q+1, so the modes of y are weighed from the offset p + m instead of p.
-- Both proofs are by induction on x, following the defining equations of
-- `Arithmetic.FermionBasis.degree` and `Arithmetic.FermionEnergy.weightFrom`.

open import Arithmetic.FermionBasis using (State; degree)
open import Arithmetic.FermionEnergy using (weightFrom; energy)
open import Data.Bool.Base using (true; false)
open import Data.Nat.Base using (ℕ; suc; _+_; _*_)
open import Data.Nat.Properties using (+-assoc; +-suc; +-identityʳ)
open import Data.Vec.Base using ([]; _∷_; _++_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong; trans; sym)

private variable m n : ℕ

-- Degree is a monoid homomorphism from (State, ++, []) to (ℕ, +, 0).
degree-++ : (x : State m) (y : State n) → degree (x ++ y) ≡ degree x + degree y
degree-++ []          y = refl
degree-++ (false ∷ x) y = degree-++ x y
degree-++ (true ∷ x)  y = cong suc (degree-++ x y)

-- The suffix y of x ++ y starts at mode p + m, where m is the length of x.
weightFrom-++ : ∀ p (x : State m) (y : State n) →
                weightFrom p (x ++ y) ≡ weightFrom p x + weightFrom (p + m) y
weightFrom-++ p [] y = cong (λ q → weightFrom q y) (sym (+-identityʳ p))
weightFrom-++ {suc m} p (false ∷ x) y =
  trans (weightFrom-++ (suc p) x y)
        (cong (λ q → weightFrom (suc p) x + weightFrom q y) (sym (+-suc p m)))
weightFrom-++ {suc m} p (true ∷ x) y =
  trans (cong ((2 * p + 1) +_) (weightFrom-++ (suc p) x y))
  (trans (sym (+-assoc (2 * p + 1) (weightFrom (suc p) x) (weightFrom (suc p + m) y)))
         (cong (λ q → ((2 * p + 1) + weightFrom (suc p) x) + weightFrom q y) (sym (+-suc p m))))

-- Energy counts modes from 0, so the suffix is weighed from the length of
-- the prefix.
energy-++ : (x : State m) (y : State n) → energy (x ++ y) ≡ energy x + weightFrom m y
energy-++ x y = weightFrom-++ 0 x y
