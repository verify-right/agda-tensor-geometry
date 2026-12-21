{-# OPTIONS --safe --without-K #-}
module Arithmetic.BalancedTensorSumExample where

open import Data.Nat.Base using (ℕ; _≤_; z≤n)
import Data.Nat.Properties as N
open import Data.Fin.Base using (Fin)
open import Data.List.Base using ([]; _∷_)
import Relation.Binary.PropositionalEquality as E
private V = N.+-*-commutativeSemiring
open import Arithmetic.NormalizedPrice V V _≤_ using (Normalized)
open import Arithmetic.NormalizedSum V V _≤_ N.≤-reflexive N.≤-trans N.≤-antisym N.+-mono-≤
  using (module Binary)
open import Arithmetic.BalancedTensorSum V V _≤_ N.≤-reflexive N.≤-trans N.≤-antisym N.+-mono-≤
  using (module Bounds)
open import Tensor.Finite V using (Tensor)
open import Algebra.Properties.Semiring.Sum N.+-*-semiring using (sum)

-- Three matrices need two binary levels. The linear envelope gives
-- five copies of the common bound, including when a matrix vanishes.
module Three (P : Normalized 2) (law : Binary.NonzeroStep P) where
  open Normalized P
  bound : ∀ (A : Fin 3 → Tensor (2 ∷ 2 ∷ [])) → (∀ i → price (A i) ≤ 2) →
    price (λ x → sum (λ i → A i x)) ≤ 10
  bound A = Bounds.balanced P (Binary.complete P (λ a → a N.≟ 0) law)
    E.refl 2 z≤n 2 A
