{-# OPTIONS --safe --without-K #-}
-- Catalytic comparison of finite sums.  If Cat xᵢ yᵢ for each term, then
-- Cat (Σ xᵢ) (Σ yᵢ); in particular Cat (L·x) (L·y) for the natural multiple
-- by the list length L.  Folds `Algebra.CatalyticSum.combine` from `cat-refl` at 0.
open import Algebra.Bundles using (CommutativeSemiring)
open import Relation.Binary.Core using (Rel)
open import Level using (_⊔_)
module Algebra.CatalyticSumList {c ℓ p} (R : CommutativeSemiring c ℓ)
  (_≲_ : Rel (CommutativeSemiring.Carrier R) p) where

open CommutativeSemiring R
open import Algebra.CatalyticOrder R _≲_
import Algebra.CatalyticSum
open import Data.List.Base using (List; []; _∷_; foldr; replicate)
open import Data.List.Relation.Binary.Pointwise using (Pointwise; []; _∷_)
open import Data.Nat.Base using (ℕ; zero; suc)

module _ (M : Monotone) (NZ : Carrier → Set (c ⊔ ℓ ⊔ p))
  (one : NZ 1#) (mul : ∀ {a b} → NZ a → NZ b → NZ (a * b))
  (add : ∀ {a b} → NZ a → NZ (a + b)) where

  open Nonzero M NZ one mul add
  open import Algebra.CatalyticSum R _≲_ using ()
  open Monotone M
  combine = Algebra.CatalyticSum.combine R _≲_ M NZ one mul add

  sumL : List Carrier → Carrier
  sumL = foldr _+_ 0#

  cat-sum : ∀ {xs ys} → Pointwise Cat xs ys → Cat (sumL xs) (sumL ys)
  cat-sum []       = cat-refl
  cat-sum (h ∷ hs) = combine h (cat-sum hs)

  -- Natural multiples: n·x is the sum of n copies of x.
  nat-mul : ℕ → Carrier → Carrier
  nat-mul n x = sumL (replicate n x)

  cat-nat-mul : ∀ n {x y} → Cat x y → Cat (nat-mul n x) (nat-mul n y)
  cat-nat-mul zero    h = cat-refl
  cat-nat-mul (suc n) h = combine h (cat-nat-mul n h)
