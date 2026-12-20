{-# OPTIONS --safe --without-K #-}
module Arithmetic.CrossingInverseExample where

open import Data.Nat.Base using (ℕ; _+_)
open import Data.Nat.Properties using (+-*-semiring; +-*-commutativeSemiring; +-identityʳ)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Empty using (⊥)
open import Data.Product.Base using (_,_)
open import Relation.Nullary using (¬_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans)
open import Matrix.Base +-*-semiring using (_≋_; _·_; I)
open import Arithmetic.Crossing +-*-commutativeSemiring using (Quad; rev; Cut; cut; eval; Works; factor; factor-law)
open import Arithmetic.CrossingRowMap +-*-commutativeSemiring using (row)
open import Arithmetic.CrossingInverse +-*-commutativeSemiring

-- The two-element swap, its own left inverse.
swap : Fin 2 → Fin 2 → ℕ
swap zero zero = 0
swap zero (suc zero) = 1
swap (suc zero) zero = 1
swap (suc zero) (suc zero) = 0

involution : swap · swap ≋ I
involution zero zero = refl
involution zero (suc zero) = refl
involution (suc zero) zero = refl
involution (suc zero) (suc zero) = refl

-- f carries the whole swap pairing; g has no channels and evaluates to 0.
f : Cut 2 2 4
f = factor (pairing swap)

g : Cut 2 2 0
g = cut (λ _ _ ()) (λ _ _ ())

paired : Paired swap f g
paired q = sym (trans (+-identityʳ _) (factor-law (pairing swap) q))

certificate : Works (row swap f) (row swap g)
certificate = invert swap swap involution f g paired

sample : Fin 2 → Quad 2 2
sample i = (i , i) , i , i

-- Before the row map the pair misses the diagonal entry 1.
unpaired : ¬ Works f g
unpaired w = absurd (w (sample zero))
  where
  absurd : 1 ≡ 0 → ⊥
  absurd ()

-- After the row map both diagonal samples give 1, by computation.
fixed : ∀ i → eval (row swap f) (sample i) + eval (row swap g) (rev (sample i)) ≡ 1
fixed zero = refl
fixed (suc zero) = refl
