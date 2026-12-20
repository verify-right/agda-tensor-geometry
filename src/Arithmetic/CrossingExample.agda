{-# OPTIONS --safe --without-K #-}
module Arithmetic.CrossingExample where

open import Data.Nat.Base using (ℕ; _+_)
open import Data.Nat.Properties using (+-*-commutativeSemiring; +-identityʳ)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Product.Base using (_,_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym)
open import Arithmetic.Crossing +-*-commutativeSemiring
open import Arithmetic.CrossingCharge +-*-commutativeSemiring using (apply)
open import Arithmetic.WireRewrite +-*-commutativeSemiring using (substitute)

A B : Quad 2 2 → ℕ
A q@((zero , _) , _) = wirePair q
A ((suc _ , _) , _) = 0
B ((zero , _) , _) = 0
B q@((suc _ , _) , _) = wirePair q

partition : ∀ q → wirePair q ≡ A q + B q
partition q@((zero , _) , _) = sym (+-identityʳ (wirePair q))
partition ((suc _ , _) , _) = refl

f g : Cut 2 2 4
f = factor A
g = factor (λ q → B (rev q))

certificate : Works f g
certificate = split A B partition

sample : Fin 2 → Quad 2 2
sample i = (i , i) , i , i

both : eval f (sample zero) + eval g (rev (sample (suc zero))) ≡ 2
both = refl

weighted : 5 ≡ 2 + (3 + 0)
weighted = substitute (branches f g certificate) 2 (λ { zero → 2 ; (suc zero) → 3 }) sample

row : Fin 1 → Fin 2 → ℕ
row _ zero = 2
row _ (suc zero) = 3

dot : apply row (λ _ → 4) zero ≡ 20
dot = refl
