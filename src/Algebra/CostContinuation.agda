{-# OPTIONS --safe --without-K #-}
-- Continuation combinators for a fixed answer type.
--
-- For an answer type A and an input type X,
--   J X = (X → A) → A.
-- A value of J X produces an answer from any continuation X → A.
-- `return x` feeds x to that continuation. `bind p f` runs p and then f,
-- passing the outer continuation through. `escape a` answers with a and
-- ignores the continuation. An element of X is used only by passing it to
-- a continuation, so it is available only while producing an answer or
-- another J-result.
--
-- The two unit laws hold by computation, including the η-rule for functions:
--   bind (return x) f ≡ f x
--   bind p return ≡ p.
-- No function extensionality, excluded middle, or double-negation elimination
-- is used. This is the continuation monad with a fixed answer type
-- (Moggi, Notions of computation and monads, Information and Computation
-- 93 (1991), 55–92, https://doi.org/10.1016/0890-5401(91)90052-4).
module Algebra.CostContinuation {ℓa} (A : Set ℓa) where

open import Level using (Level; _⊔_)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl)

-- J X is the type of computations that answer in A, given a continuation from X.
J : ∀ {ℓ} → Set ℓ → Set (ℓ ⊔ ℓa)
J X = (X → A) → A

-- Embed a value by feeding it to the continuation.
return : ∀ {ℓ} {X : Set ℓ} → X → J X
return x = λ k → k x

-- Sequence a continuation computation with a function that produces another.
bind : ∀ {ℓx ℓy} {X : Set ℓx} {Y : Set ℓy} → J X → (X → J Y) → J Y
bind p f = λ k → p (λ x → f x k)

-- Answer immediately, discarding the continuation.
escape : ∀ {ℓ} {X : Set ℓ} → A → J X
escape a = λ _ → a

-- Left unit: binding a returned value is applying the function.
bind-return : ∀ {ℓx ℓy} {X : Set ℓx} {Y : Set ℓy}
              (x : X) (f : X → J Y) →
              bind (return x) f ≡ f x
bind-return x f = refl

-- Right unit: binding return does nothing.
bind-returnʳ : ∀ {ℓ} {X : Set ℓ} (p : J X) → bind p return ≡ p
bind-returnʳ p = refl
