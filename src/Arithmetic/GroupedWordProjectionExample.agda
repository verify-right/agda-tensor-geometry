{-# OPTIONS --safe --without-K #-}
-- (S ⊕ T)^{⊗2} ≥ ⟨2⟩ ⊗ S ⊗ T for one-leg tensors S = T = (1) over ℕ: the two copies are
-- the words 10 and 01. The projection reads the coordinates of (S ⊕ T)^{⊗2} at the
-- embedded indices; both copy coordinates of ⟨2⟩ ⊗ S ⊗ T have entry 1.
module Arithmetic.GroupedWordProjectionExample where

open import Data.Nat.Base using (ℕ)
open import Data.Nat.Properties using (+-*-commutativeSemiring)
open import Data.Fin.Base using (zero; suc)
open import Data.List.Base using ([]; _∷_)
open import Data.Unit.Base using (tt)
open import Data.Product.Base using (_,_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Tensor.Legwise using (end; leg)
open import Tensor.Finite +-*-commutativeSemiring using (Tensor; act)
open import Tensor.Restriction +-*-commutativeSemiring using (maps)
open Tensor.Legwise.Ops +-*-commutativeSemiring using (direct; power)
open import Arithmetic.GroupedWordProjection +-*-commutativeSemiring

S T : Tensor (1 ∷ [])
S _ = 1
T _ = 1

private
  P = maps (grouped-word-projection end S T 2 1)
  X = power (direct (leg end) S T) 2

copy-0 : act P X (zero , tt) ≡ 1
copy-0 = refl

copy-1 : act P X (suc zero , tt) ≡ 1
copy-1 = refl
