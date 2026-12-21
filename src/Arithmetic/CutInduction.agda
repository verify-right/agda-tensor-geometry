{-# OPTIONS --safe --without-K #-}
-- Nonnegativity on a finite binary decomposition of an excess.
--
-- Each internal node satisfies e(left) + e(right) ≤ e(parent). One source of
-- that inequality is Arithmetic.CutExcess.cut-excess. If every leaf is
-- nonnegative, every node is nonnegative. A sibling that is itself
-- nonnegative may be discarded: e(left) ≤ e(parent).
--
-- Eto, The Integers We Thought We Knew, the inductive step of A.6–A.10.
-- https://hexagonmath.org/pdf/2612.04265v1#page=45
-- Addition is not inverted. The one-sided bound is monotonicity at zero.
open import Level using (Level)
open import Relation.Binary.PropositionalEquality using (_≡_; subst; sym)

module Arithmetic.CutInduction
  {a ℓ : Level} {G : Set a}
  (_+_ : G → G → G) (_≤_ : G → G → Set ℓ)
  (0# : G)
  (≤-trans : ∀ {x y z} → x ≤ y → y ≤ z → x ≤ z)
  (monoʳ : ∀ x {y z} → y ≤ z → (x + y) ≤ (x + z))
  (monoˡ : ∀ {x y} z → x ≤ y → (x + z) ≤ (y + z))
  (+-identityʳ : ∀ x → (x + 0#) ≡ x)
  (+-comm : ∀ x y → (x + y) ≡ (y + x))
  (≤-respˡ : ∀ {x y z} → x ≡ y → x ≤ z → y ≤ z)
  (≤-respʳ : ∀ {x y z} → y ≡ z → x ≤ y → x ≤ z)
  where

data Tree (A : Set) : Set where
  leaf : A → Tree A
  join : Tree A → Tree A → Tree A

module _ {A : Set} (e : Tree A → G)
  (leaves : ∀ a → 0# ≤ e (leaf a))
  (split : ∀ l r → (e l + e r) ≤ e (join l r)) where

  -- 0 ≤ e(t) at every node.
  nonnegative : ∀ t → 0# ≤ e t
  nonnegative (leaf a) = leaves a
  nonnegative (join l r) = ≤-trans zero-sum (split l r)
    where
    zero-sum : 0# ≤ (e l + e r)
    zero-sum = ≤-trans
      (≤-respˡ (+-identityʳ 0#) (monoˡ 0# (nonnegative l)))
      (monoʳ (e l) (nonnegative r))

  -- e(left) ≤ e(parent) once the discarded sibling is nonnegative.
  retainˡ : ∀ l r → 0# ≤ e r → e l ≤ e (join l r)
  retainˡ l r r≥0 = ≤-trans
    (≤-respˡ (+-identityʳ (e l)) (monoʳ (e l) r≥0))
    (split l r)

  retainʳ : ∀ l r → 0# ≤ e l → e r ≤ e (join l r)
  retainʳ l r l≥0 = ≤-trans
    (≤-respʳ (sym (+-comm (e l) (e r))) step)
    (split l r)
    where
    step : e r ≤ (e r + e l)
    step = ≤-respˡ (+-identityʳ (e r)) (monoʳ (e r) l≥0)
