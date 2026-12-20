{-# OPTIONS --safe --without-K #-}
-- Direct sum of two 1×1 matrices over ℕ: diag(2, 3).  The entries computed by `direct`
-- agree definitionally with `direct-inl`, `direct-inr` and `direct-mixed`.
module Arithmetic.DirectEntryExample where

open import Data.Nat.Base using (ℕ)
open import Data.Nat.Properties using (+-*-commutativeSemiring)
open import Data.Fin.Base using (zero; suc)
open import Data.Product.Base using (_,_)
open import Data.Unit.Base using (tt)
open import Data.List.Base using ([]; _∷_)
open import Tensor.Index using (Index)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Tensor.Legwise using (end; leg)
open Tensor.Legwise.Ops +-*-commutativeSemiring using (direct)

D : Index (2 ∷ 2 ∷ []) → ℕ
D = direct {1 ∷ 1 ∷ []} {1 ∷ 1 ∷ []} (leg (leg end)) (λ _ → 2) (λ _ → 3)

top-left : D (zero , zero , tt) ≡ 2
top-left = refl

bottom-right : D (suc zero , suc zero , tt) ≡ 3
bottom-right = refl

off-diagonal : D (zero , suc zero , tt) ≡ 0
off-diagonal = refl
