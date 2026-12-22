{-# OPTIONS --safe --without-K #-}
-- `Arithmetic.SquarePairProduct` over ℕ at q = 2. A fully matched product index, reached through `section`
-- from a matched index of `SquarePairedTarget.output`, gives value 1; a primary mismatch on the a-pair,
-- through the same embeddings, gives value 0.
module Arithmetic.SquarePairProductExample where

open import Data.Empty using (⊥)
open import Data.Nat.Properties using (+-*-commutativeSemiring)
open import Data.Fin.Base using (Fin; zero; suc; combine)
open import Data.Product.Base using (_,_)
open import Data.Unit.Base using (tt)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
import Tensor.Legwise
open Tensor.Legwise.Ops +-*-commutativeSemiring using (kron)
open import Arithmetic.SquareDiagonalPairs +-*-commutativeSemiring using (pairₐ; pairᵦ; zip-pairs)
open import Arithmetic.SquarePairProduct +-*-commutativeSemiring (λ ())
  using (section; matched-index; kron-value; entry)

-- The matched output index at q = 2, a = α = 1, b = β = 0.
matched-output : _
matched-output = matched-index 2 (suc zero) (suc zero) zero zero

-- Its section is a fully matched product index; the entry is 1, both by computation and via `kron-value`.
matched : kron (zip-pairs 2) (pairₐ 2) (pairᵦ 2) (section 2 matched-output) ≡ 1
matched = refl

matched-value : kron (zip-pairs 2) (pairₐ 2) (pairᵦ 2) (section 2 matched-output) ≡ 1
matched-value = kron-value 2 (suc zero) (suc zero) zero zero

-- `entry` records that this value cannot be the zero entry.
matched-nonzero : kron (zip-pairs 2) (pairₐ 2) (pairᵦ 2) (section 2 matched-output) ≡ 0 → ⊥
matched-nonzero = entry 2 (suc zero) (suc zero) zero zero

c₂ : Fin 2 → Fin 2 → Fin 4
c₂ = combine {2} {2}

-- The a-pair's outer labels, 0 and 1, mismatch; the b-pair matches. The product entry is 0.
mismatch : kron (zip-pairs 2) (pairₐ 2) (pairᵦ 2)
  (section 2 (c₂ zero zero , c₂ (suc zero) zero , c₂ zero zero , c₂ zero zero , zero , tt)) ≡ 0
mismatch = refl
