{-# OPTIONS --safe --without-K #-}
-- Closure operators on families of generators.
--
-- `g ∋ p` says that p is one of the generators g; `C g p` says that g generates p. The two
-- operations are those of a monad relative to `_∋_`, for predicates ordered by inclusion:
-- `return` puts generators in the closure, and `bind` says that whatever generates g also
-- generates all of C g. Monotonicity, idempotence and invariance follow.
--
-- Relative monads: Altenkirch, Chapman, Uustalu, Monads need not be endofunctors,
-- https://doi.org/10.2168/LMCS-11(1:3)2015
-- Only the operations are required. The monad equations between proofs are not stated.
module Relation.ClosureOperator where

open import Data.Product.Base using (_×_; _,_)
open import Level using (Level; _⊔_)

record ClosureOperator {a p m c : Level} {G : Set a} {P : Set p}
  (_∋_ : G → P → Set m) (C : G → P → Set c) : Set (a ⊔ p ⊔ m ⊔ c) where
  field
    return : ∀ {g x} → g ∋ x → C g x
    bind   : ∀ {g h x} → (∀ {y} → g ∋ y → C h y) → C g x → C h x

  map : ∀ {g h x} → (∀ {y} → g ∋ y → h ∋ y) → C g x → C h x
  map f = bind (λ m → return (f m))

  -- Generators that generate each other have the same closure.
  same : ∀ {g h} → (∀ {y} → g ∋ y → C h y) → (∀ {y} → h ∋ y → C g y) →
    ∀ {x} → (C g x → C h x) × (C h x → C g x)
  same f k = bind f , bind k
