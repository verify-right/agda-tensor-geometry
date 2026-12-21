{-# OPTIONS --safe --without-K #-}
-- Over ℕ, one leg, the injection Fin 2 → Fin 3 with 0 ↦ 1 and 1 ↦ 2.
-- The zero extension of (4, 5) is (0, 4, 5). On the empty shape the
-- extension of a scalar is that scalar.
module Arithmetic.ScatterRestrictionExample where

open import Data.Nat.Properties using (+-*-commutativeSemiring)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.List.Base using ([]; _∷_)
open import Data.Product.Base using (_,_)
open import Data.Unit.Base using (tt)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Tensor.Finite +-*-commutativeSemiring using (Tensor)
open import Arithmetic.ScatterRestriction +-*-commutativeSemiring

e : Fin 2 → Fin 3
e zero           = suc zero
e (suc zero)     = suc (suc zero)
e (suc (suc ()))

e-inj : ∀ {i j} → e i ≡ e j → i ≡ j
e-inj {zero}         {zero}         _ = refl
e-inj {zero}         {suc zero}     ()
e-inj {suc zero}     {zero}         ()
e-inj {suc zero}     {suc zero}     _ = refl
e-inj {suc (suc ())} {j}            _
e-inj {i}            {suc (suc ())} _

leg : Injs (3 ∷ []) (2 ∷ [])
leg = (e , e-inj) ∷ []

T : Tensor (2 ∷ [])
T (zero , tt)          = 4
T (suc zero , tt)      = 5
T (suc (suc ()) , tt)

extend-at-1 : zero-extend leg T (suc zero , tt) ≡ 4
extend-at-1 = refl

extend-at-0 : zero-extend leg T (zero , tt) ≡ 0
extend-at-0 = refl

extend-at-2 : zero-extend leg T (suc (suc zero) , tt) ≡ 5
extend-at-2 = refl

empty-scalar : ∀ (c : Tensor []) → zero-extend [] c tt ≡ c tt
empty-scalar c = refl
