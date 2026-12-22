{-# OPTIONS --safe --without-K #-}
-- `front` for the placed price `spread` of `Arithmetic.SquarePriceTransportExample`:
-- the centre O is the first leg, at site 7, in front of a, a′, b, b′ at 10, 20, 30, 40.
module Arithmetic.SquareFrontPushExample where

open import Data.Nat.Base using (ℕ; _≤_; z≤n) renaming (suc to sucⁿ)
open import Data.Nat.Properties using (≤-refl; ≤-trans; ≤-reflexive)
open import Data.Nat.Properties using (+-*-commutativeSemiring)
open import Data.List.Base using (_∷_; [])
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Product.Base using (_,_)
open import Data.Unit.Base using (tt)
open import Function.Base using (_∘_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym)
open import Tensor.Finite +-*-commutativeSemiring using (Tensor; Shape)
open import Arithmetic.SquarePriceTransport +-*-commutativeSemiring using (splice; skip)
open import Arithmetic.SquarePriceTransportExample using (price; spread-splice; T; square4)
open import Arithmetic.StarRestriction +-*-commutativeSemiring using (extend)
import Arithmetic.SquareFrontPush +-*-commutativeSemiring as FP

open FP.Front {P = ℕ} _≤_ ≤-refl ≤-trans price using (Push; front)

push : Push
push = record { splice-price = λ ds es T i nz y → ≤-reflexive (sym (spread-splice ds es y)) }

-- Centre first, at site 7.
sites : Fin 5 → ℕ
sites zero = 7
sites (suc zero) = 10
sites (suc (suc zero)) = 20
sites (suc (suc (suc zero))) = 30
sites (suc (suc (suc (suc zero)))) = 40
sites (suc (suc (suc (suc (suc ())))))

-- price T ≤ price (extend T) at the nonzero tensor T, both equal to 10 + 20 + 30 + 40.
front-T : price (sites ∘ suc) T ≤ price sites (extend T)
front-T = front push T (zero , zero , zero , zero , tt) (λ ()) sites

both : price sites (extend T) ≡ 100
both = refl
