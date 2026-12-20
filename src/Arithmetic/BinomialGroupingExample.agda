{-# OPTIONS --safe --without-K #-}
-- Computations for `Arithmetic.BinomialGrouping` over ℕ, checked by `refl`.
--
--   `count-words`, `count-degree`
--                 Σ_x 1 = 16 and Σ_{|x|=2} 1 = C(4,2) = 6 over the words of length 4;
--   `power-split` (S ⊕ T)^{⊗2} is the sum of three restriction images, one for each
--                 degree k, of ⟨C(2,k)⟩ ⊗ S^{⊗k} ⊗ T^{⊗(2−k)}.
--
-- In `power-split`, S = (2) and T = (3) are 1×1 matrices, so S ⊕ T = diag(2,3) and
-- (S ⊕ T)^{⊗2} = diag(4,6,6,9) on two legs of dimension 4. Coordinate 2a + b of a leg
-- takes its first factor from S when a = 0 and from T when a = 1, and likewise its
-- second factor with b. A word x ∈ {0,1}² (1 = S) therefore owns the diagonal entry at
-- coordinate `slot x`, and its block is reached from the 1×1 tensor S^{⊗k} ⊗ T^{⊗(2−k)}
-- by the coordinate vector e_{slot x} on both legs. Mixed words give the zero entries
-- off the diagonal (`mixed`).
module Arithmetic.BinomialGroupingExample where

open import Data.Nat.Base using (ℕ; _*_; _^_; _∸_; _+_)
open import Data.Nat.Properties using (+-*-commutativeSemiring; _≟_)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Fin using (#_)
open import Data.Fin.Properties using (all?)
open import Data.Bool.Base using (true; false)
open import Data.Vec.Base using ([]; _∷_)
open import Data.List.Base using ([]; _∷_)
open import Data.Product.Base using (_,_)
open import Data.Unit.Base using (tt)
open import Relation.Nullary.Decidable using (toWitness)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Tensor.Finite +-*-commutativeSemiring
open import Tensor.Legwise using (Zip; end; leg)
open Tensor.Legwise.Ops +-*-commutativeSemiring using (direct; power)
open import Tensor.Restriction +-*-commutativeSemiring using (maps)
open import Arithmetic.FermionBasis using (State; choose)
open import Arithmetic.CopyRestriction +-*-commutativeSemiring using (⟨_⟩⊗_)
open import Arithmetic.BinomialGrouping +-*-commutativeSemiring

count-words : sumWords {4} (λ _ → 1) ≡ 16
count-words = refl

count-degree : sumDegree {4} 2 (λ _ → 1) ≡ 6
count-degree = refl

------------------------------------------------------------------------
-- (S ⊕ T)^{⊗2} for 1×1 blocks

S T : Tensor (1 ∷ 1 ∷ [])
S _ = 2
T _ = 3

blocks : Zip _+_ (1 ∷ 1 ∷ []) (1 ∷ 1 ∷ []) (2 ∷ 2 ∷ [])
blocks = leg (leg end)

square : Tensor (4 ∷ 4 ∷ [])
square = power (direct blocks S T) 2

-- S^{⊗k} ⊗ T^{⊗(2−k)}, a 1×1 tensor.
source : ℕ → Tensor (1 ∷ 1 ∷ [])
source k y = S y ^ k * T y ^ (2 ∸ k)

slot : State 2 → Fin 4
slot (true  ∷ true  ∷ []) = # 0
slot (true  ∷ false ∷ []) = # 1
slot (false ∷ true  ∷ []) = # 2
slot (false ∷ false ∷ []) = # 3

-- The coordinate vector e_{slot x} on both legs.
embed : State 2 → Maps (4 ∷ 4 ∷ []) (1 ∷ 1 ∷ [])
embed x = (λ a _ → I a (slot x)) ∷ (λ a _ → I a (slot x)) ∷ []

-- The image of ⟨C(2,k)⟩ ⊗ S^{⊗k} ⊗ T^{⊗(2−k)} under the witness of degree k.
image : ℕ → Tensor (4 ∷ 4 ∷ [])
image k = act (maps (fixed-degree-restricts k embed (source k))) (⟨ choose 2 k ⟩⊗ source k)

mixed : square (# 1 , # 2 , tt) ≡ 0
mixed = refl

degree-one : image 1 (# 1 , # 1 , tt) ≡ 6
degree-one = refl

power-split : ∀ i j → square (i , j , tt) ≡ image 0 (i , j , tt) + image 1 (i , j , tt) + image 2 (i , j , tt)
power-split = toWitness {a? = all? λ i → all? λ j →
  square (i , j , tt) ≟ image 0 (i , j , tt) + image 1 (i , j , tt) + image 2 (i , j , tt)} tt
