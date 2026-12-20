{-# OPTIONS --safe --without-K #-}
-- (S ⊕ T)^{⊗1} reassembled from its two degree groups, for one-leg tensors S = (2),
-- T = (3) over ℕ. The degree-1 group (word "true") is S itself, the degree-0 group
-- (word "false") is T; `Arithmetic.WordReassembly.reassembly` recovers each entry from
-- its own group, with the other group contributing 0.
module Arithmetic.WordReassemblyExample where

open import Data.Nat.Base using (ℕ; _+_)
open import Data.Nat.Properties using (+-*-commutativeSemiring)
open import Data.Fin.Base using (zero; suc)
open import Data.List.Base using ([]; _∷_)
open import Data.Unit.Base using (tt)
open import Data.Product.Base using (_,_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Tensor.Finite +-*-commutativeSemiring using (Tensor)
open import Tensor.Legwise using (Zip; end; leg)
open Tensor.Legwise.Ops +-*-commutativeSemiring using (direct; power)
open import Arithmetic.WordReassembly +-*-commutativeSemiring

S T : Tensor (1 ∷ [])
S _ = 2
T _ = 3

private
  Z : Zip _+_ (1 ∷ []) (1 ∷ []) (1 + 1 ∷ [])
  Z = leg {d = 1} {e = 1} end
  X = power (direct Z S T) 1

-- The reassembled sum, for each of the two entries of (S ⊕ T)^{⊗1}, computes back to
-- the entry itself.
entry-S : X (zero , tt) ≡ 2
entry-S = reassembly S T 1 (zero , tt)

entry-T : X (suc zero , tt) ≡ 3
entry-T = reassembly S T 1 (suc zero , tt)
