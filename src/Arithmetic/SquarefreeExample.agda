{-# OPTIONS --safe --without-K #-}
module Arithmetic.SquarefreeExample where

open import Arithmetic.Squarefree
open import Data.Nat.Base using (ℕ; _*_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

sf12 : sf 12 (λ ()) ≡ 3
sf12 = refl

sf18 : sf 18 (λ ()) ≡ 2
sf18 = refl

-- sf (3² · 2) = sf 2
sf-9·2 : sf (3 * 3 * 2) (λ ()) ≡ sf 2 (λ ())
sf-9·2 = sf-square 3 2 (λ ()) (λ ())
