{-# OPTIONS --safe --without-K #-}
open import Algebra.Bundles using (CommutativeSemiring)

-- Pushing a matrix onto the first wire of a Crossing.Cut: composing a
-- row map with the left factor and relating the resulting evaluation to
-- the original one through the semiring sum.
module Arithmetic.CrossingRowMap {c ℓ} (R : CommutativeSemiring c ℓ) where

open CommutativeSemiring R using (Carrier; _≈_; _*_; semiring; sym; trans; setoid; *-assoc)
open import Matrix.Base semiring
  using (Matrix; sum; sum-cong-≋; ∑-comm; *-distribˡ-sum; *-distribʳ-sum)
open import Arithmetic.Crossing R using (Cut; cut; eval)
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (_,_)
open import Relation.Binary.Reasoning.Setoid setoid

private variable m n r : ℕ

-- Compose a row map B onto the first wire of f: apply B to the left
-- factor's first index, summing over the intermediate index, and leave
-- the right factor unchanged.
row : Matrix m m → Cut m n r → Cut m n r
row B f = cut (λ i y t → sum (λ s → B i s * Cut.left f s y t)) (Cut.right f)

-- Constructive counterpart of Factors.rowMap_entry,
-- https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/LinearAlgebra/SpectralBooks/Fermion/FermionFactor.lean
row-entry : (B : Matrix m m) (f : Cut m n r) (i j : Fin m) (y z : Fin n) →
            eval (row B f) ((i , j) , y , z) ≈ sum (λ t → B i t * eval f ((t , j) , y , z))
row-entry {m} {n} {r} B f i j y z = begin
  sum (λ t → sum (λ s → B i s * Cut.left f s y t) * Cut.right f j z t)
    ≈⟨ sum-cong-≋ {r} (λ t → *-distribʳ-sum (Cut.right f j z t) (λ s → B i s * Cut.left f s y t)) ⟩
  sum (λ t → sum (λ s → (B i s * Cut.left f s y t) * Cut.right f j z t))
    ≈⟨ ∑-comm {r} {m} (λ t s → (B i s * Cut.left f s y t) * Cut.right f j z t) ⟩
  sum (λ s → sum (λ t → (B i s * Cut.left f s y t) * Cut.right f j z t))
    ≈⟨ sum-cong-≋ {m} (λ s → sum-cong-≋ {r} (λ t → *-assoc (B i s) (Cut.left f s y t) (Cut.right f j z t))) ⟩
  sum (λ s → sum (λ t → B i s * (Cut.left f s y t * Cut.right f j z t)))
    ≈⟨ sum-cong-≋ {m} (λ s → sym (*-distribˡ-sum (B i s) (λ t → Cut.left f s y t * Cut.right f j z t))) ⟩
  sum (λ t → B i t * eval f ((t , j) , y , z))
    ∎
