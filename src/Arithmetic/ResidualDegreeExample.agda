{-# OPTIONS --safe --without-K #-}
module Arithmetic.ResidualDegreeExample where

open import Algebra.Bundles using (CommutativeSemiring)
open import Data.Nat.Base using (ℕ; zero; suc; _≤_; _+_; _*_; s≤s; z≤n; _<_)
open import Data.Nat.Properties using (+-*-commutativeSemiring; _≤?_)
open import Data.Fin.Base using (Fin; zero; suc; toℕ)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open CommutativeSemiring +-*-commutativeSemiring using (semiring)
open import Algebra.Properties.Semiring.Sum semiring using (sum)
open import Arithmetic.ResidualDegree semiring

-- cap = 3, target t = 1. Values 4 and 5 sit in the prefix; the tail is zero.
f : Fin 4 → ℕ
f zero                   = 4
f (suc zero)             = 5
f (suc (suc zero))       = 0
f (suc (suc (suc zero))) = 0
f (suc (suc (suc (suc ()))))

le : 1 ≤ 3
le = s≤s z≤n

kept : sum f ≡ 9
kept = refl

prefix-value : sum f ≡ sum (λ i → f (prefix-at 3 1 le i))
prefix-value = prefix 3 1 le f above
  where
  above : ∀ i → 1 < toℕ i → f i ≡ 0
  above zero ()
  above (suc zero) (s≤s ())
  above (suc (suc zero)) _ = refl
  above (suc (suc (suc zero))) _ = refl
  above (suc (suc (suc (suc ())))) _

-- Degrees 0 and 1 of (2 + 3X)(7 + 5X) at total degree 1, with cap 2.
-- The index 2 is above the target and contributes zero.
a b : ℕ → ℕ
a zero          = 2
a (suc zero)    = 3
a (suc (suc _)) = 0
b zero          = 5
b (suc zero)    = 7
b (suc (suc _)) = 0

term : Fin 3 → ℕ
term i = on-bound 1 a b (toℕ i) (toℕ i ≤? 1)

-- The carrier sum is head + (next + 0).
guarded : sum term ≡ 2 * 7 + (3 * 5 + 0)
guarded = convolution 2 1 (s≤s z≤n) a b term
  (λ i le → on-bound-fits 1 a b i le)
  (λ i gt → on-bound-above 1 a b i gt)

computed : sum term ≡ 29
computed = refl
