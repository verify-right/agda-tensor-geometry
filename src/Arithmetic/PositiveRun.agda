{-# OPTIONS --safe --without-K #-}
-- n advances of a positive-part step.
--
-- A run records a starting Steps value and n advances. An advance from
-- s to t assumes old t ≡ next s, that every second coordinate of old s
-- lies in [-B, B], and that the cross sum of old s is nonpositive. The
-- quantity of the run is the positive-part square after those advances:
-- base (old s) when n is zero, and the quantity of the remaining run
-- otherwise.
--
-- Each stored step adds one cell to both next and old, so the two lists
-- have the same length. A link old t ≡ next s keeps that length, and
-- therefore keeps the coefficient
--
--   c = natℚ (length (old s)) * (B * B).
--
-- PositiveBound.grow-bound, which receives 0 ≤ B, says that one advance
-- raises the square by at most c. PositiveAdvance.advance-base identifies
-- the next square with that growth. The advances are a chain of n
-- increments of c, and BoundChain.chain-le gives
--
--   value r ≤ base (old s) + natℚ n * c.

module Arithmetic.PositiveRun where

open import Data.List.Base using (length)
open import Data.List.Relation.Unary.All using (All)
open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Rational.Base using (ℚ; 0ℚ; _+_; _*_; _≤_)
open import Arithmetic.PositiveAdvance as Adv using (Steps; old; next; advance-base)
open import Arithmetic.PositiveBound using (InBound; grow-bound)
open import Arithmetic.PositiveIncrement using (base; grow; cross)
open import Arithmetic.BoundChain as BC using (Chain; chain-le)
open import Arithmetic.NatRational using (natℚ)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; trans; cong; subst₂)

-- Both lists gain one cell per stored step.
next-length : ∀ s → length (next s) ≡ length (old s)
next-length Adv.[]              = refl
next-length (Adv.step _ _ _ s) = cong suc (next-length s)

-- A link to the advanced list preserves that common length.
link-length : ∀ {s t} → old t ≡ next s → length (old t) ≡ length (old s)
link-length {s} eq = trans (cong length eq) (next-length s)

-- A starting state and n recorded advances.
data Run (B : ℚ) : Steps → ℕ → Set where
  stop : ∀ s → Run B s zero
  more : ∀ {s t n} →
         All (InBound B) (old s) →
         cross (old s) ≤ 0ℚ →
         old t ≡ next s →
         Run B t n →
         Run B s (suc n)

-- The positive-part square after the recorded advances.
value : ∀ {B s n} → Run B s n → ℚ
value (stop s)       = base (old s)
value (more _ _ _ r) = value r

-- The advances form n increments of natℚ (length (old s)) * (B * B).
run-chain : ∀ {B s n} → 0ℚ ≤ B → (r : Run B s n) →
            Chain (natℚ (length (old s)) * (B * B))
                  (base (old s)) (value r) n
run-chain _ (stop _) = BC.stop
run-chain {B} 0≤B (more {s = s} {t = t} {n = n} bd c≤0 link tail) =
  BC.step inc moved
  where
  inc : grow (old s) ≤ base (old s) + natℚ (length (old s)) * (B * B)
  inc = grow-bound (old s) 0≤B bd c≤0

  cEq : natℚ (length (old t)) * (B * B) ≡
        natℚ (length (old s)) * (B * B)
  cEq = cong (λ k → natℚ k * (B * B)) (link-length link)

  bEq : base (old t) ≡ grow (old s)
  bEq = trans (cong base link) (advance-base s)

  moved : Chain (natℚ (length (old s)) * (B * B))
                (grow (old s)) (value tail) n
  moved = subst₂ (λ c m → Chain c m (value tail) n) cEq bEq
                 (run-chain 0≤B tail)

-- n advances raise the positive-part square by at most n copies of c.
run-le : ∀ {B s n} → 0ℚ ≤ B → (r : Run B s n) →
         value r ≤ base (old s) + natℚ n * (natℚ (length (old s)) * (B * B))
run-le 0≤B r = chain-le (run-chain 0≤B r)
