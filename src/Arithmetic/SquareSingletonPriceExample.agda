{-# OPTIONS --safe --without-K #-}
-- Arithmetic.SquareSingletonPrice at q = 2, using the `spread` price of
-- Arithmetic.SquarePriceTransportExample: the centre leg O costs nothing,
-- wherever it is placed, because it has dimension 1.
module Arithmetic.SquareSingletonPriceExample where

open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Nat.Properties using (+-*-commutativeSemiring)
open import Data.List.Base using ([])
open import Data.Fin.Base using (Fin; zero; suc)
open import Function.Base using (_∘_)
open import Relation.Nullary using (¬_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; trans)
open import Arithmetic.SquarePriceTransport +-*-commutativeSemiring
  using (splice; skip)
open import Arithmetic.SquarePriceTransportExample using (price; adjoin)
open import Arithmetic.SquareSingletonPrice +-*-commutativeSemiring {P = ℕ} {C = ℕ} _≡_ refl trans
  price using (vertices; vertexTensor; singleton-at-O)

------------------------------------------------------------------------
-- q = 2: the vertex legs have dimension 4, matching SquareWireDelta's I.

nontrivial : ¬ (1 ≡ 0)
nontrivial ()

-- Sites: the four vertices at 10, 20, 30, 40, the centre O at 7.
sites : Fin 5 → ℕ
sites zero                            = 10
sites (suc zero)                      = 20
sites (suc (suc zero))                = 30
sites (suc (suc (suc zero)))          = 40
sites (suc (suc (suc (suc zero))))    = 7
sites (suc (suc (suc (suc (suc ())))))

-- The matched index (0,0) for both pairs.
pt : Fin 2
pt = zero

-- The singleton-at-end instance at q = 2: the centre leg costs nothing.
centre-free : price sites (splice (vertices 2) [] (vertexTensor 2)) ≡
              price (sites ∘ skip (vertices 2) []) (vertexTensor 2)
centre-free = singleton-at-O adjoin nontrivial 2 pt pt pt pt sites

-- Both sides evaluate to the same price: 10 + 20 + 30 + 40.
value : price sites (splice (vertices 2) [] (vertexTensor 2)) ≡ 100
value = refl

value-4 : price (sites ∘ skip (vertices 2) []) (vertexTensor 2) ≡ 100
value-4 = refl

-- Moving the centre to any other site leaves the price unchanged.
moved : ℕ → Fin 5 → ℕ
moved s zero                         = 10
moved s (suc zero)                   = 20
moved s (suc (suc zero))             = 30
moved s (suc (suc (suc zero)))       = 40
moved s (suc (suc (suc (suc zero)))) = s
moved s (suc (suc (suc (suc (suc ())))))

centre-anywhere : ∀ s → price (moved s) (splice (vertices 2) [] (vertexTensor 2)) ≡ 100
centre-anywhere s = refl
