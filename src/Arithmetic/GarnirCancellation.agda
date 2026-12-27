{-# OPTIONS --safe --without-K #-}

-- Cancellation step of the Garnir relation.
--
-- Let X = A ∪ B be the Garnir set of a tableau t.  Two points of X lie in one row of t,
-- so some transposition τ ∈ S_X fixes the tabloid.  Every g ∈ S_X pairs with gτ, which has
-- the opposite sign, so the signed sum over S_X splits as (Σ_{r ∈ R} sgn r · r)(1 − τ)
-- for a transversal R of ⟨τ⟩.  This module proves the abstract consequence: if τ v = v,
-- every pair r v − (rτ) v vanishes, hence so does the signed sum over R.
-- The coset decomposition of S_X over S_A × S_B and the passage from tabloids to
-- polytabloids e_t = κ_t {t} are not formalised here.
-- References: James, LNM 682, §7 (Garnir relations); Fulton, Young Tableaux, §7.4.

module Arithmetic.GarnirCancellation where

open import Algebra.Bundles using (AbelianGroup)
open import Data.List.Base using (List; []; _∷_)


open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Data.List.Relation.Unary.All using (All; []; _∷_)

module _ {c ℓ} (V : AbelianGroup c ℓ) where
  open AbelianGroup V renaming (Carrier to M)
  open import Relation.Binary.Reasoning.Setoid setoid

  -- r v − (rτ) v
  pair : M → M → M
  pair x y = x ∙ y ⁻¹

  -- Σ over a transversal, each entry the two values r v and (rτ) v
  pairs : List (M × M) → M
  pairs []             = ε
  pairs ((x , y) ∷ ps) = pair x y ∙ pairs ps

  -- if every pair agrees (τ v = v), the signed sum over the transversal is 0
  pairs-cancel : ∀ ps → All (λ p → proj₁ p ≈ proj₂ p) ps → pairs ps ≈ ε
  pairs-cancel [] [] = refl′
    where refl′ = AbelianGroup.refl V
  pairs-cancel ((x , y) ∷ ps) (x≈y ∷ a) = begin
    pair x y ∙ pairs ps ≈⟨ ∙-cong (trans′ (∙-cong x≈y (AbelianGroup.refl V)) (inverseʳ y)) (pairs-cancel ps a) ⟩
    ε ∙ ε               ≈⟨ identityˡ ε ⟩
    ε                   ∎
    where trans′ = AbelianGroup.trans V
