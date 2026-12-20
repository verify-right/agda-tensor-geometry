{-# OPTIONS --safe --without-K #-}
open import Algebra.Bundles using (CommutativeSemiring)

-- Removing a first-wire pairing from both cuts of a crossing.
--
-- A pair of cuts f, g is paired by a matrix C when
--   C i j · δ(y,z) ≈ eval f ((i,j),y,z) + eval g ((i,j),z,y)
-- for every index. Works f g is the case C = I. Composing a row map B
-- onto both cuts turns a pairing by C into a pairing by B · C, so a
-- left inverse B of C (B · C ≋ I) turns a pairing by C into Works.
-- No determinant, field or right inverse is used.
--
-- Constructive counterpart of the row-map step of exists_integral_factors,
-- https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/LinearAlgebra/SpectralBooks/Fermion/FermionFactor.lean
module Arithmetic.CrossingInverse {c ℓ} (R : CommutativeSemiring c ℓ) where

open CommutativeSemiring R
  using (Carrier; _≈_; _+_; _*_; semiring; sym; trans; setoid; *-assoc; *-cong; distribˡ; +-cong; refl)
open import Matrix.Base semiring using (Matrix; _≋_; _·_; I; sum; sum-cong-≋; *-distribʳ-sum)
open import Algebra.Properties.Semiring.Sum semiring using (∑-distrib-+)
open import Arithmetic.Crossing R using (Quad; rev; Cut; eval; Works)
open import Arithmetic.CrossingRowMap R using (row; row-entry)
open import Data.Nat.Base using (ℕ)
open import Data.Product.Base using (_,_)
open import Relation.Binary.Reasoning.Setoid setoid

private variable m n r s : ℕ

-- The crossing with the first-wire delta replaced by C.
pairing : Matrix m m → Quad m n → Carrier
pairing C ((i , j) , y , z) = C i j * I y z

-- Works f g is definitionally Paired I f g.
Paired : Matrix m m → Cut m n r → Cut m n s → Set ℓ
Paired C f g = ∀ q → pairing C q ≈ eval f q + eval g (rev q)

-- A row map B carries a pairing by C to a pairing by B · C.
row-paired : (B C : Matrix m m) (f : Cut m n r) (g : Cut m n s) →
             Paired C f g → Paired (B · C) (row B f) (row B g)
row-paired {m} B C f g h ((i , j) , y , z) = begin
  sum (λ t → B i t * C t j) * I y z
    ≈⟨ *-distribʳ-sum (I y z) (λ t → B i t * C t j) ⟩
  sum (λ t → (B i t * C t j) * I y z)
    ≈⟨ sum-cong-≋ {m} (λ t → trans (*-assoc (B i t) (C t j) (I y z)) (*-cong refl (h ((t , j) , y , z)))) ⟩
  sum (λ t → B i t * (eval f ((t , j) , y , z) + eval g ((t , j) , z , y)))
    ≈⟨ sum-cong-≋ {m} (λ t → distribˡ (B i t) (eval f ((t , j) , y , z)) (eval g ((t , j) , z , y))) ⟩
  sum (λ t → B i t * eval f ((t , j) , y , z) + B i t * eval g ((t , j) , z , y))
    ≈⟨ ∑-distrib-+ {m} _ _ ⟩
  sum (λ t → B i t * eval f ((t , j) , y , z)) + sum (λ t → B i t * eval g ((t , j) , z , y))
    ≈⟨ +-cong (sym (row-entry B f i j y z)) (sym (row-entry B g i j z y)) ⟩
  eval (row B f) ((i , j) , y , z) + eval (row B g) ((i , j) , z , y)
    ∎

-- Equal pairing matrices give equivalent pairing conditions.
paired-cong : {C D : Matrix m m} (f : Cut m n r) (g : Cut m n s) →
              C ≋ D → Paired C f g → Paired D f g
paired-cong f g e h q@((i , j) , y , z) = trans (*-cong (sym (e i j)) refl) (h q)

-- A left inverse of the pairing matrix removes it from both cuts.
invert : (B C : Matrix m m) → B · C ≋ I → (f : Cut m n r) (g : Cut m n s) →
         Paired C f g → Works (row B f) (row B g)
invert B C left f g h = paired-cong (row B f) (row B g) left (row-paired B C f g h)
