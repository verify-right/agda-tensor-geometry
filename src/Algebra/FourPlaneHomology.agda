{-# OPTIONS --safe --without-K #-}
-- Higher homology of a four-plane arrangement in 𝔽₂³.
-- Planes A₁ = ⟨e₁,e₂⟩, A₂ = ⟨e₂,e₃⟩, A₃ = ⟨e₁,e₃⟩, A₄ = ⟨e₁+e₂, e₂+e₃⟩. Pairwise intersections are lines and
-- triple intersections are 0, so the subspace deletion complex (`Algebra.DeletionComplex`) has
-- dim C⁰ = 3, dim C⁻¹ = 8, dim C⁻² = 6, C⁻³ = C⁻⁴ = 0. The boundary maps below send a basis of C⁻ˢ into
-- ⊕_{|V|=s−1} 𝔽₂³ (generated from experiments/arrangement_homology.py; signs vanish over 𝔽₂).
-- Ranks (by `refl`): rank d₁ = 3, rank d₂ = 5, hence
--   dim H⁰ = 3 − 3 = 0,  dim H⁻¹ = 8 − 3 − 5 = 0,  dim H⁻² = 6 − 5 = 1   (`homology`).
-- So nonzero homology occurs in degree −2, below the degree −1 of the three-subspace defect.
-- Euler check (`Algebra.EulerCharacteristic`): 3 − 8 + 6 = 1 = dim H⁻².
module Algebra.FourPlaneHomology where

open import Data.Nat.Base using (ℕ; _∸_)
open import Data.Fin.Base using (Fin)
open import Data.Fin.Properties using (_≟_)
open import Data.Vec.Base using (Vec; []; _∷_; lookup)
open import Data.Product.Base using (_×_; _,_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Freyd.F2 using (F; o; i; isField; inverse)
open import LinearAlgebra.Elimination isField _≟_ inverse using (Matrix; module Solve)

private
  table : ∀ {r c} → Vec (Vec F c) r → Matrix r c
  table rows x y = lookup (lookup rows x) y

d1 : Matrix 8 3
d1 = table ((i ∷ o ∷ o ∷ []) ∷ (i ∷ i ∷ o ∷ []) ∷ (o ∷ o ∷ i ∷ []) ∷ (o ∷ i ∷ o ∷ []) ∷ (i ∷ o ∷ o ∷ []) ∷ (o ∷ o ∷ i ∷ []) ∷ (i ∷ i ∷ o ∷ []) ∷ (o ∷ i ∷ i ∷ []) ∷ [])

rank-d1 : Solve.rank d1 ≡ 3
rank-d1 = refl

d2 : Matrix 6 12
d2 = table ((o ∷ i ∷ o ∷ o ∷ i ∷ o ∷ o ∷ o ∷ o ∷ o ∷ o ∷ o ∷ []) ∷ (i ∷ o ∷ o ∷ o ∷ o ∷ o ∷ i ∷ o ∷ o ∷ o ∷ o ∷ o ∷ []) ∷ (i ∷ i ∷ o ∷ o ∷ o ∷ o ∷ o ∷ o ∷ o ∷ i ∷ i ∷ o ∷ []) ∷ (o ∷ o ∷ o ∷ o ∷ o ∷ i ∷ o ∷ o ∷ i ∷ o ∷ o ∷ o ∷ []) ∷ (o ∷ o ∷ o ∷ o ∷ i ∷ i ∷ o ∷ o ∷ o ∷ o ∷ i ∷ i ∷ []) ∷ (o ∷ o ∷ o ∷ o ∷ o ∷ o ∷ i ∷ o ∷ i ∷ i ∷ o ∷ i ∷ []) ∷ [])

rank-d2 : Solve.rank d2 ≡ 5
rank-d2 = refl


homology : _≡_ {A = ℕ × ℕ × ℕ} ((3 ∸ Solve.rank d1) , (8 ∸ Solve.rank d1 ∸ Solve.rank d2) , (6 ∸ Solve.rank d2)) (0 , 0 , 1)
homology = refl
