{-# OPTIONS --safe --without-K #-}
-- A constant zero price tests the assembly, not logarithmic normalization.
module Arithmetic.SquareValueExample where

open import Data.Nat.Base using (ℕ; _≤_; z≤n; s≤s)
import Data.Nat.Properties as N
open import Data.Integer.Properties using (+-*-commutativeSemiring)
open import Relation.Binary.PropositionalEquality using (_≡_)
open import Arithmetic.LinearOverheadExample using (counts)
open import Arithmetic.SquareAlphabetExample using (H; inv)
open import Arithmetic.SquareAlphabet +-*-commutativeSemiring using (square)
open import Arithmetic.SquareValue N.+-0-commutativeMonoid _≤_
  N.≤-reflexive N.≤-trans N.+-mono-≤
open import Tensor.Finite +-*-commutativeSemiring using (Tensor)

open Value (λ _ → 0) (λ _ _ _ → z≤n) (λ _ → z≤n) counts
  (λ {a} {b} {d} → N.+-cancelʳ-≤ d a b) +-*-commutativeSemiring

price : ∀ {ds} → Tensor ds → ℕ
price _ = 0

open Bounds price (λ _ _ → z≤n) (λ _ → z≤n) (λ _ _ → z≤n)

hadamard : price (square H) ≡ 0
hadamard = exact N.≤-antisym (λ ()) (λ _ _ _ _ → z≤n)
  (λ _ → z≤n) (λ _ _ → z≤n) (λ _ _ _ _ → z≤n)
  (s≤s z≤n) H H inv
