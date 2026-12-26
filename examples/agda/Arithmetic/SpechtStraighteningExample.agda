{-# OPTIONS --safe --without-K #-}
-- Example for Arithmetic.BracketStraightening and Arithmetic.SpechtStraightening, shapes (2,2) and (2,3).
--
-- A tableau is written by its columns: [03|12] has the columns (0,3) and (1,2), so its rows are 0 1 and 3 2.
--   (2,2)  v[03|12] = − v[01|23] + v[02|13]                      (`straighten-22`, `entries-22`)
--   (2,3)  v[45|23|01] = v[01|23|45], as v is a product over the columns      (`collected-23`)
--   (2,3)  v[05|14|23] = − v[02|14|35] + v[03|14|25]                  (`straighten-23`)
-- The results are computed by the rewriting and compared by `refl`; `examples/python/garnir_straightening.py` gives
-- the same combinations. That they represent v_t at every word is the general theorem `straighten-polytabloid`.
module Arithmetic.SpechtStraighteningExample where

open import Data.Nat.Base using (_≡ᵇ_)
open import Data.Fin.Base using (Fin; toℕ)
open import Data.Fin.Patterns using (0F; 1F; 2F; 3F; 4F; 5F)
open import Data.Bool.Base using (Bool; true; false; _∧_; if_then_else_)
open import Data.List.Base using (List; []; _∷_; map; tabulate)
open import Data.Vec.Base using ([]; _∷_)
open import Data.Product.Base using (_×_; _,_)
open import Data.Integer.Base as ZB using (ℤ; +_; -[1+_])
import Data.Integer.Properties as Z
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

open import Tensor.WordBasis using (Perm)
open import Arithmetic.SpechtStandard using (tab)
open import Arithmetic.BeltRelation Z.+-*-commutativeRing using (lc)
open import Arithmetic.BracketStraightening
open import Arithmetic.SpechtStraightening
open import Arithmetic.SpechtStandardExample using (mkPerm)

------------------------------------------------------------------------
-- Shape (2,2)

T22 : Array {4}
T22 = (0F ∷ 3F ∷ []) ∷ (1F ∷ 2F ∷ []) ∷ []

straighten-22 : straighten T22 ≡
  (-[1+ 0 ] , (0F ∷ 1F ∷ []) ∷ (2F ∷ 3F ∷ []) ∷ []) ∷
  (+ 1      , (0F ∷ 2F ∷ []) ∷ (1F ∷ 3F ∷ []) ∷ []) ∷ []
straighten-22 = refl

-- The same tableau as a bijection from boxes to entries.
t22 : Perm 4
t22 = mkPerm (0 ∷ 3 ∷ 1 ∷ 2 ∷ []) (0 ∷ 2 ∷ 3 ∷ 1 ∷ []) _ _

-- The entries of the standard tableaux, box by box, with their coefficients.
entries-22 : map (λ (c , s) → c , tabulate (λ b → toℕ (Perm.π (tab s) b))) (straightenTab 2 2 t22) ≡
  (-[1+ 0 ] , 0 ∷ 1 ∷ 2 ∷ 3 ∷ []) ∷ (+ 1 , 0 ∷ 2 ∷ 1 ∷ 3 ∷ []) ∷ []
entries-22 = refl

------------------------------------------------------------------------
-- Shape (2,3)

private
  sameCol : List (Fin 6) → List (Fin 6) → Bool
  sameCol [] [] = true
  sameCol (x ∷ A) (y ∷ B) = (toℕ x ≡ᵇ toℕ y) ∧ sameCol A B
  sameCol _ _ = false

  sameArray : Array {6} → Array {6} → Bool
  sameArray [] [] = true
  sameArray (A ∷ T) (B ∷ U) = sameCol A B ∧ sameArray T U
  sameArray _ _ = false

  -- The coefficient of S in a combination.
  coefficient : Comb {6} → Array {6} → ℤ
  coefficient l S = lc l (λ U → if sameArray U S then + 1 else + 0)

  array6 : (a b c d e f : Fin 6) → Array {6}
  array6 a b c d e f = (a ∷ b ∷ []) ∷ (c ∷ d ∷ []) ∷ (e ∷ f ∷ []) ∷ []

-- The five standard arrays.
standard-23 : List (Array {6})
standard-23 = array6 0F 1F 2F 3F 4F 5F ∷ array6 0F 1F 2F 4F 3F 5F ∷ array6 0F 2F 1F 3F 4F 5F
  ∷ array6 0F 2F 1F 4F 3F 5F ∷ array6 0F 3F 1F 4F 2F 5F ∷ []

collected-23 : map (coefficient (straighten (array6 4F 5F 2F 3F 0F 1F))) standard-23 ≡ + 1 ∷ + 0 ∷ + 0 ∷ + 0 ∷ + 0 ∷ []
collected-23 = refl

straighten-23 : map (coefficient (straighten (array6 0F 5F 1F 4F 2F 3F))) standard-23 ≡ + 0 ∷ + 0 ∷ + 0 ∷ -[1+ 0 ] ∷ + 1 ∷ []
straighten-23 = refl
