{-# OPTIONS --safe --without-K #-}
-- Reciprocals of the nonzero elements of an ordered domain.
module Arithmetic.OrderedDomainInverse where

open import Arithmetic.OrderedDomain using (OrderedDomain)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)

record Inverse (K : OrderedDomain) : Set where
  open OrderedDomain K using (Carrier; _*_; 0#; 1#)
  field
    inv : ∀ d → d ≢ 0# → Carrier
    inv-r : ∀ d (nz : d ≢ 0#) → d * inv d nz ≡ 1#
