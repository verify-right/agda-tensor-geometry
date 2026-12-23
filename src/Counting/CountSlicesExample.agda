{-# OPTIONS --safe --without-K #-}
-- Pairs (a, b) of vectors in (Fin 2)² with equal first entries: 8 of 16 pairs.
-- Slicing over b gives the fibre counts 2 + 2 + 2 + 2.
module Counting.CountSlicesExample where

open import Data.Fin.Base using (Fin)
open import Data.Fin.Properties using (_≟_)
open import Data.Nat.Base using (ℕ)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Relation.Nullary using (Dec)
import Data.Nat.Properties as NP
open import Algebra.Properties.CommutativeMonoid.Sum NP.+-0-commutativeMonoid using (sum)
open import Data.Vec.Base using (Vec; head)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Counting.Finite using (Finite; count; vectors; to)
open import Counting.CountProduct using (finite-×)
open import Counting.CountSlices

V : Finite (Vec (Fin 2) 2)
V = vectors 2 2

Same : Vec (Fin 2) 2 × Vec (Fin 2) 2 → Set
Same ab = head (proj₁ ab) ≡ head (proj₂ ab)

R? : ∀ ab → Dec (Same ab)
R? (a , b) = head a ≟ head b

pairs : count (finite-× V V) {P = Same} R? ≡ 8
pairs = refl

slice : Fin 4 → ℕ
slice j = count V {P = λ a → Same (a , to V j)} (λ a → R? (a , to V j))

sliced : count (finite-× V V) {P = Same} R? ≡ sum {4} slice
sliced = count-slices V V {R = Same} R?

slices : sum {4} slice ≡ 8
slices = refl
