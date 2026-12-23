{-# OPTIONS --safe --without-K #-}
-- Taxicab perimeter of the edges (1,0), (2,0), (1,1) is 1 + 2 + 2 = 5, and
-- the merged edges (3,0), (1,1) have perimeter 3 + 2 = 5.
module Arithmetic.ParallelMergePerExample where

open import Arithmetic.L1Length using (ℓ¹; ℓ¹-homogeneous)
open import Arithmetic.OrderedGroup using (ℚ-group; ℚ-scaling)
open import Arithmetic.ParallelMerge using (mergeAdj)
open import Arithmetic.ParallelMergePer
open import Arithmetic.PolygonPerimeter using (Per)
open import Arithmetic.ProjectionChain using (Upper)
open import Data.List.Base using (List; []; _∷_)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.Product.Base using (_,_)
open import Data.Rational.Base using (ℚ; 0ℚ; 1ℚ; _+_; _<_)
import Data.Rational.Properties as Q
open import Data.Sum.Base using (inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (refl)

private
  two three five : ℚ
  two = 1ℚ + 1ℚ
  three = two + 1ℚ
  five = three + two

original : Per ℚ-group ℓ¹ ((1ℚ , 0ℚ) ∷ (two , 0ℚ) ∷ (1ℚ , 1ℚ) ∷ []) (1ℚ + (two + (two + 0ℚ)))
original = Per.cons refl (Per.cons refl (Per.cons refl Per.nil))

0<1 : 0ℚ < 1ℚ
0<1 = Q.positive⁻¹ 1ℚ

0<2 : 0ℚ < two
0<2 = Q.positive⁻¹ two

ups : All Upper ((1ℚ , 0ℚ) ∷ (two , 0ℚ) ∷ (1ℚ , 1ℚ) ∷ [])
ups = inj₂ (refl , 0<1) ∷ inj₂ (refl , 0<2) ∷ inj₁ 0<1 ∷ []

merged : Per ℚ-group ℓ¹ (mergeAdj ((1ℚ , 0ℚ) ∷ (two , 0ℚ) ∷ (1ℚ , 1ℚ) ∷ [])) (1ℚ + (two + (two + 0ℚ)))
merged = mergeAdj-Per ℚ-group ℓ¹ ℚ-scaling ℓ¹-homogeneous ups original
