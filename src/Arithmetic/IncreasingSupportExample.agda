{-# OPTIONS --safe --without-K #-}
-- Words of length 2 over Fin 4: [0,2] and [0,3] have different supports (1,0,1,0) and (1,0,0,1);
-- the increasing word [1,3] is recovered from its support (0,1,0,1).
module Arithmetic.IncreasingSupportExample where

open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Bool.Base using (true; false)
open import Data.Integer.Properties using (+-*-commutativeRing)
open import Data.Vec.Base using (Vec; _∷_; [])
open import Data.Product.Base using (_,_)
open import Data.Unit.Polymorphic.Base using (tt)
open import Data.Nat.Base using (z≤n; s≤s)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Polynomial.SquarefreeCoefficient +-*-commutativeRing using (supp)
open import Arithmetic.IncreasingSupport +-*-commutativeRing

K₁ K₂ : Vec (Fin 4) 2
K₁ = zero ∷ suc (suc zero) ∷ []
K₂ = zero ∷ suc (suc (suc zero)) ∷ []

supports : supp K₁ ≡ (true ∷ false ∷ true ∷ false ∷ [])
supports = refl

injectivity : supp K₁ ≡ supp K₁ → K₁ ≡ K₁
injectivity e = supp-injective K₁ K₁ (z≤n , s≤s z≤n , tt) (z≤n , s≤s z≤n , tt) e
