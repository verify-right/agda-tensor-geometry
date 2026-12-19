{-# OPTIONS --safe --without-K #-}
-- M = ℤ/2 ⊕ ℤ/4 and N = ℤ/2 ⊕ ℤ/4 at p = 2, by evaluation.
--   Σ_{i,j} min(eᵢ, fⱼ) = min(1,1) + min(1,2) + min(2,1) + min(2,2) = 1 + 1 + 1 + 2 = 5,
-- so M ⊗ N and Tor₁(M, N) both have length 5 and the Künneth total is 10. The same 5 comes out of the
-- brute-force computation in `checks/check_kunneth_tor.py` (Smith cokernel and enumerated kernels).
module Arithmetic.KunnethLayerExample where

open import Data.Nat.Base using (ℕ; _+_)
open import Data.List.Base using (List; []; _∷_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Arithmetic.KunnethLayer using (pairs; pairs-comm)

es fs : List ℕ
es = 1 ∷ 2 ∷ []
fs = 1 ∷ 2 ∷ []

common-length : pairs es fs ≡ 5
common-length = refl

kunneth-length : pairs es fs + pairs es fs ≡ 10
kunneth-length = refl

symmetric : pairs es fs ≡ pairs fs es
symmetric = pairs-comm es fs

-- An asymmetric pair: M = ℤ/2, N = ℤ/8 ⊕ ℤ/8 gives min(1,3) + min(1,3) = 2.
small : pairs (1 ∷ []) (3 ∷ 3 ∷ []) ≡ 2
small = refl
