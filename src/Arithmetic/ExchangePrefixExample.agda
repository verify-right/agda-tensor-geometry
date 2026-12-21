{-# OPTIONS --safe --without-K #-}
-- Executable instance of Arithmetic.ExchangePrefix over the integers.
module Arithmetic.ExchangePrefixExample where

open import Data.Integer.Base using (ℤ; +_)
open import Data.Integer.Properties using (+-*-commutativeSemiring)
open import Data.List.Base using ([]; _∷_)
open import Data.Fin.Base using (zero)
open import Data.Unit.Base using (tt)
open import Data.Product.Base using (_,_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

open import Arithmetic.ExchangePrefix +-*-commutativeSemiring

-- A rank-1 tensor on the empty shape: the scalar 9.
scalar : Tensor []
scalar tt = + 9

-- Insert the distinguished site and 2 auxiliary sites, then move the
-- distinguished site past both: exchange lands it at the canonical
-- all-zero point again, so the extension still reads off 9.
_ : exchangeT 2 (extend 3 scalar) (exchange 2 (insert 3 tt)) ≡ + 9
_ = refl

-- `exchange` and `unexchange` really invert each other at this index.
_ : unexchange 2 (exchange 2 (insert 3 tt)) ≡ (insert 3 tt)
_ = unexchange-exchange 2 (insert 3 tt)

-- `exchange` fixes the canonical fresh-site index (`placement`).
_ : exchange 2 (insert 3 tt) ≡ insert 3 tt
_ = placement 2 tt
