{-# OPTIONS --safe --without-K #-}
-- Upper bounds on tensor rank for ⟨2⟩ and W over ℕ, checked by computation (`refl`).
--
--   ⟨2⟩ = e₀⊗e₀⊗e₀ + e₁⊗e₁⊗e₁          has a decomposition with 2 terms,
--   W   = e₁⊗e₀⊗e₀ + e₀⊗e₁⊗e₀ + e₀⊗e₀⊗e₁   has a decomposition with 3 terms.
--
-- Only upper bounds are formalised: rank ⟨2⟩ = 2 and rank W = 3 need lower bounds, which
-- come from flattening ranks (⟨2⟩, W) and are not proved in this module.
-- Both tensors are defined from their support, independently of the decompositions.
-- Reference: Landsberg, Tensors: Geometry and Applications, AMS 2012, §2.4 and §10.
module Tensor.TensorRankBasicExample where

open import Data.Nat.Base using (ℕ; zero; suc; _+_; _≡ᵇ_)
open import Data.Nat.Properties using (+-*-commutativeSemiring)
open import Data.Fin.Base using (Fin; toℕ) renaming (zero to fz; suc to fs)
open import Data.Bool.Base using (Bool; if_then_else_)
open import Data.List.Base using ([]; _∷_)
open import Data.Product.Base using (_,_)
open import Data.Unit.Base using (tt)
open import Relation.Binary.PropositionalEquality using (refl)
open import Tensor.Finite +-*-commutativeSemiring using (Tensor)
open import Tensor.Decomposition +-*-commutativeSemiring using (Exact; exact; Pure; _∷_; [])
open import Tensor.Index using (Shape)

shape : Shape
shape = 2 ∷ 2 ∷ 2 ∷ []

bit : ℕ → Fin 2 → ℕ
bit a i = if toℕ i ≡ᵇ a then 1 else 0

⟨2⟩ : Tensor shape
⟨2⟩ (i , j , k , tt) = if (toℕ i ≡ᵇ toℕ j) then (if toℕ j ≡ᵇ toℕ k then 1 else 0) else 0

W : Tensor shape
W (i , j , k , tt) = if toℕ i + toℕ j + toℕ k ≡ᵇ 1 then 1 else 0

rank⟨2⟩≤2 : Exact ⟨2⟩ 2
rank⟨2⟩≤2 = exact (λ m → bit (toℕ m) ∷ bit (toℕ m) ∷ bit (toℕ m) ∷ [])
  λ where
    (fz , fz , fz , tt) → refl
    (fz , fz , fs fz , tt) → refl
    (fz , fs fz , fz , tt) → refl
    (fz , fs fz , fs fz , tt) → refl
    (fs fz , fz , fz , tt) → refl
    (fs fz , fz , fs fz , tt) → refl
    (fs fz , fs fz , fz , tt) → refl
    (fs fz , fs fz , fs fz , tt) → refl

rankW≤3 : Exact W 3
rankW≤3 = exact (λ { fz → bit 1 ∷ bit 0 ∷ bit 0 ∷ []
                   ; (fs fz) → bit 0 ∷ bit 1 ∷ bit 0 ∷ []
                   ; (fs (fs fz)) → bit 0 ∷ bit 0 ∷ bit 1 ∷ [] })
  λ where
    (fz , fz , fz , tt) → refl
    (fz , fz , fs fz , tt) → refl
    (fz , fs fz , fz , tt) → refl
    (fz , fs fz , fs fz , tt) → refl
    (fs fz , fz , fz , tt) → refl
    (fs fz , fz , fs fz , tt) → refl
    (fs fz , fs fz , fz , tt) → refl
    (fs fz , fs fz , fs fz , tt) → refl
