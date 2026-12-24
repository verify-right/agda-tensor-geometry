{-# OPTIONS --safe --without-K #-}
-- Calibrated weights (κ = 1) for the axis directions and for the six Pythagorean
-- directions of the triples (3,4,5): the finite linear system Σ_j c_j |⟨u_j,t_i⟩| = 1.
-- Verified by `refl` on explicit rationals. κ = 1 gives half the Euclidean perimeter;
-- doubling the weights gives the perimeter (Cauchy's formula  per K = ∫₀^π width_K).
--
--   T2 = {(1,0),(0,1)}                    D2 = weights 1, 1
--   T6 = T2 ∪ {(3/5,4/5),(−4/5,3/5),(4/5,3/5),(−3/5,4/5)}
--                                         D6 = weights 1/3, 1/3 on T2 and 5/21 on the others
-- Numerical cross-check on random zonogons: examples/python/zonogon_calibration.py.
module Arithmetic.EuclideanDirectionsInstances where

open import Arithmetic.ConvexSplit using (Point)
open import Arithmetic.DirectionalWidth using (Weights)
open import Arithmetic.EuclideanDirections using (Calibrated; calibrated)
open import Data.Integer.Base using (+_; -[1+_])
open import Data.List.Base using (List; []; _∷_)
open import Data.List.Relation.Unary.All using (All; _∷_; [])
open import Data.Product.Base using (_,_)
open import Data.Rational.Base using (ℚ; _/_; 1ℚ; 0ℚ)
open import Relation.Binary.PropositionalEquality using (refl)

t₁ t₂ t₃ t₄ t₅ t₆ : Point
t₁ = 1ℚ , 0ℚ
t₂ = 0ℚ , 1ℚ
t₃ = (+ 3) / 5 , (+ 4) / 5
t₄ = -[1+ 3 ] / 5 , (+ 3) / 5
t₅ = (+ 4) / 5 , (+ 3) / 5
t₆ = -[1+ 2 ] / 5 , (+ 4) / 5

T2 T6 : List Point
T2 = t₁ ∷ t₂ ∷ []
T6 = t₁ ∷ t₂ ∷ t₃ ∷ t₄ ∷ t₅ ∷ t₆ ∷ []

-- Weight directions are the same list as T: the width in direction u is taken over u ∈ T.
D2 D6 : Weights
D2 = (t₁ , 1ℚ) ∷ (t₂ , 1ℚ) ∷ []
D6 = (t₁ , (+ 1) / 3) ∷ (t₂ , (+ 1) / 3) ∷ (t₃ , (+ 5) / 21) ∷ (t₄ , (+ 5) / 21) ∷ (t₅ , (+ 5) / 21) ∷ (t₆ , (+ 5) / 21) ∷ []

calibrated-2 : Calibrated D2 1ℚ T2
calibrated-2 = calibrated (refl ∷ refl ∷ [])

calibrated-6 : Calibrated D6 1ℚ T6
calibrated-6 = calibrated (refl ∷ refl ∷ refl ∷ refl ∷ refl ∷ refl ∷ [])
