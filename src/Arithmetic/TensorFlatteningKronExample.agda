{-# OPTIONS --safe --without-K #-}
-- rk (flat (EPR ⊗ EPR)) = 2 · 2: the 4 × 4 rank is obtained from `rank-kron`, not by evaluating a 4 × 4 search.
module Arithmetic.TensorFlatteningKronExample where

open import Data.Nat.Base using (_*_)
open import Data.List.Base using (_∷_; [])
open import Relation.Binary.PropositionalEquality using (_≡_; cong₂; trans)
open import Tensor.Legwise using (Zip; leg; end)
import Tensor.Legwise
open import Arithmetic.TensorFlattening using (QS; rk)
open import Arithmetic.TensorFlatteningExample using (EPR; cut; EPR-rank)
open import Arithmetic.TensorFlatteningKron
open Tensor.Legwise.Ops QS using (kron)

zip₂ : Zip _*_ (2 ∷ 2 ∷ []) (2 ∷ 2 ∷ []) (4 ∷ 4 ∷ [])
zip₂ = leg (leg end)

EPR⊗EPR-rank : rk (zsel₃ zip₂ cut) (kron zip₂ EPR EPR) ≡ 2 * 2
EPR⊗EPR-rank = trans (rank-kron zip₂ cut EPR EPR) (cong₂ _*_ EPR-rank EPR-rank)
