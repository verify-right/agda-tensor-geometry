{-# OPTIONS --safe --without-K #-}
-- A target retained through a finite sequence of cuts.
--
-- Each kept step discards one sibling by Arithmetic.CutInduction.retainˡ or
-- retainʳ, so that step needs the discarded sibling to be nonnegative. A
-- skipped cut carries its own inequality and is not required to split. The
-- chain from the target back to the initial region is the certificate. Along
-- it, e(target) ≤ e(initial). If the chain ends at a region of equal excess,
-- the same bound holds for the target hull.
--
-- Eto, The Integers We Thought We Knew, A.6–A.10, the passage from one cut to
-- a finite supporting sequence. https://hexagonmath.org/pdf/2612.04265v1#page=45
-- Addition is not inverted.
open import Level using (Level)
open import Relation.Binary.PropositionalEquality using (_≡_; sym)

module Arithmetic.SupportingCuts
  {a ℓ : Level} {G : Set a}
  (_+_ : G → G → G) (_≤_ : G → G → Set ℓ)
  (0# : G)
  (≤-refl : ∀ {x} → x ≤ x)
  (≤-trans : ∀ {x y z} → x ≤ y → y ≤ z → x ≤ z)
  (monoʳ : ∀ x {y z} → y ≤ z → (x + y) ≤ (x + z))
  (monoˡ : ∀ {x y} z → x ≤ y → (x + z) ≤ (y + z))
  (+-identityʳ : ∀ x → (x + 0#) ≡ x)
  (+-comm : ∀ x y → (x + y) ≡ (y + x))
  (≤-respˡ : ∀ {x y z} → x ≡ y → x ≤ z → y ≤ z)
  (≤-respʳ : ∀ {x y z} → y ≡ z → x ≤ y → x ≤ z)
  where

open import Arithmetic.CutInduction
  _+_ _≤_ 0# ≤-trans monoʳ monoˡ +-identityʳ +-comm ≤-respˡ ≤-respʳ
  public using (Tree; leaf; join; nonnegative; retainˡ; retainʳ)

-- `target` is obtained from `initial` by discarding siblings and skipping cuts.
data Chain {A : Set} (e : Tree A → G) : Tree A → Tree A → Set ℓ where
  here  : ∀ {t} → Chain e t t
  keepˡ : ∀ {l r t} → 0# ≤ e r → Chain e t l → Chain e t (join l r)
  keepʳ : ∀ {l r t} → 0# ≤ e l → Chain e t r → Chain e t (join l r)
  skip  : ∀ {s u t} → e u ≤ e s → Chain e t u → Chain e t s

module _ {A : Set} (e : Tree A → G)
  (leaves : ∀ a → 0# ≤ e (leaf a))
  (split : ∀ l r → (e l + e r) ≤ e (join l r)) where

  -- The chain is the certificate that the target survived the cuts.
  supporting : ∀ {target initial} → Chain e target initial → e target ≤ e initial
  supporting here = ≤-refl
  supporting (keepˡ {l} {r} r≥0 rest) =
    ≤-trans (supporting rest) (retainˡ e leaves split l r r≥0)
  supporting (keepʳ {l} {r} l≥0 rest) =
    ≤-trans (supporting rest) (retainʳ e leaves split l r l≥0)
  supporting (skip le rest) = ≤-trans (supporting rest) le

  -- The chain may end at an auxiliary region of the same excess as the target hull.
  at-hull : ∀ {target hull initial} → e target ≡ e hull →
    Chain e hull initial → e target ≤ e initial
  at-hull eq path = ≤-respˡ (sym eq) (supporting path)
