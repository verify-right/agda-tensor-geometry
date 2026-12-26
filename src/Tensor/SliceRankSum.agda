{-# OPTIONS --safe --without-K #-}
-- Subadditivity of slice rank: srk(S + T) ≤ srk S + srk T (`slice-add`).
-- Concatenate the two lists of slices; the total of a concatenation is the sum of the totals (`total-++`).
-- Definition of slice rank: see `Tensor.SliceRank` (Tao, Tao–Sawin).
open import Algebra.Bundles using (Semiring)
module Tensor.SliceRankSum {c ℓ} (R : Semiring c ℓ) where

open import Data.Nat.Base using (ℕ) renaming (_+_ to _+ₙ_)
open import Data.Vec.Base using (Vec; []; _∷_; _++_)
open import Data.Product.Base using (_,_)
import Relation.Binary.Reasoning.Setoid as Reasoning
open Semiring R
open Reasoning setoid
open import Tensor.SliceRank R

total-++ : ∀ {nx ny nz r s} (ss : Vec (Slice nx ny nz) r) (ts : Vec (Slice nx ny nz) s) x y z →
  total (ss ++ ts) x y z ≈ total ss x y z + total ts x y z
total-++ [] ts x y z = sym (+-identityˡ _)
total-++ (u ∷ ss) ts x y z = begin
  val u x y z + total (ss ++ ts) x y z           ≈⟨ +-cong refl (total-++ ss ts x y z) ⟩
  val u x y z + (total ss x y z + total ts x y z) ≈⟨ sym (+-assoc _ _ _) ⟩
  (val u x y z + total ss x y z) + total ts x y z ∎

slice-add : ∀ {nx ny nz r s} {S T : Tensor nx ny nz} →
  SliceRank≤ S r → SliceRank≤ T s → SliceRank≤ (λ x y z → S x y z + T x y z) (r +ₙ s)
slice-add (ss , p) (ts , q) = ss ++ ts , λ x y z →
  trans (+-cong (p x y z) (q x y z)) (sym (total-++ ss ts x y z))
