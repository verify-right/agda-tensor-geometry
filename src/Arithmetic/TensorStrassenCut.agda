{-# OPTIONS --safe --without-K #-}
-- The three single-leg flattening ranks of a three-leg tensor over a finite field are homomorphisms
-- from the tensor Strassen preorder (Arithmetic.TensorStrassen) to (ℕ, ≤, +, ·).
--
--   ρᵢ T = rank of the matrix of T with leg i against the other two legs   (i = 0, 1, 2).
--
--   * monotone:        S ≲ T  gives  ρᵢ S ≤ ρᵢ T                       (`ρ₀-mono`, `ρ₁-mono`, `ρ₂-mono`);
--   * additive:        ρᵢ (S ⊕ T) = ρᵢ S + ρᵢ T                        (`ρ₀-⊞`, `ρ₁-⊞`, `ρ₂-⊞`; legs 1, 2 via `act-swap`, `act-rot`);
--   * multiplicative:  ρᵢ (S ⊗ T) = ρᵢ S · ρᵢ T                        (`ρ₀-⊗`, `ρ₁-⊗`, `ρ₂-⊗`);
--   * unit and zero:   ρᵢ 𝟙 = 1 and ρᵢ 𝟘 = 0                          (`ρ₀-𝟙`, `ρ₁-𝟙`, `ρ₂-𝟙`, `ρ₀-𝟘`, `ρ₁-𝟘`, `ρ₂-𝟘`).
-- Monotonicity is `Tensor.CutFlattenMono.rank-flatten-mono` for the cut {i} | rest, additivity is
-- `Tensor.CutFlattenSum.rank-flatten-direct`, multiplicativity is `Tensor.CutFlattenEquality.rank-flatten-kronCut-≡`;
-- the legs 1 and 2 reduce to leg 0 by the leg permutations of `Tensor.LegPermutation`
-- (`Tensor.FlatteningRankProduct`).  These are the spectral-point laws of Strassen, "The asymptotic spectrum of
-- tensors", J. Reine Angew. Math. 384 (1988), 102–152, https://doi.org/10.1515/crll.1988.384.102, §2.
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
module Arithmetic.TensorStrassenCut {q : ℕ}
  {_⊕_ _⊗_ : Fin q → Fin q → Fin q} {⊖_ : Fin q → Fin q} {𝟘 𝟙 : Fin q}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → _⊗_ x y ≡ 𝟙)
  (nontrivial : 𝟙 ≢ 𝟘) where

open import Algebra.Bundles using (CommutativeRing)
open import Data.Nat.Base as N using (_≤_; _+_; _*_)
open import Data.Vec.Base as V using (Vec; toList)
open import Data.List.Base using (List; []; _∷_)
open import Data.Fin.Properties using (_≟_)
import Tensor.Legwise
open import Tensor.Legwise using (Zip; leg; end)
open import Relation.Binary.PropositionalEquality using (refl; trans; sym; cong₂)
open import LinearAlgebra.Elimination isField _≟_ inverse using (Field; module Solve)
open import Tensor.FlatteningRankProduct isField inverse nontrivial
  using (r₀; r₁; r₂; r₀-mono; r₁-mono; r₂-mono; r₀-cong; r₀-K; r₁-K; r₂-K; r₀-one; swap₁₂)
open import Tensor.CutFlattenSum isField inverse nontrivial using (rank-flatten-direct; zip-++)
open import Tensor.CutFlattenUnit isField inverse nontrivial using (rank-flatten-zero; zeroT)
open import Tensor.Finite (CommutativeRing.commutativeSemiring Field) using (Tensor)
open Tensor.Legwise.Ops (CommutativeRing.commutativeSemiring Field) using (direct)
open import Tensor.LegPermutation (CommutativeRing.commutativeSemiring Field) using (swap₀₁; rot; swapMaps; rotMaps; act-swap; act-rot)
open import Tensor.Finite (CommutativeRing.commutativeSemiring Field) using (act)
open Tensor.Legwise.Ops (CommutativeRing.commutativeSemiring Field) using (left; right)
open import Arithmetic.TensorRestrictionSemiring (CommutativeRing.commutativeSemiring Field) 3
  using (PTensor; _,ᵖ_; tensor)
  renaming (_⊕_ to _⊞_; _⊗_ to _⊠_; 𝟙 to 𝟙ᵀ; 𝟘 to 𝟘ᵀ)
open import Arithmetic.TensorStrassenNat (CommutativeRing.commutativeSemiring Field) using (_≲_)
open import Arithmetic.TensorKronLaws (CommutativeRing.commutativeSemiring Field) using (𝟏)

-- The ranks on placed tensors (the shape is matched to expose the three legs).
ρ₀ ρ₁ ρ₂ : PTensor → ℕ
ρ₀ ((_ V.∷ _ V.∷ _ V.∷ V.[]) ,ᵖ t) = r₀ t
ρ₁ ((_ V.∷ _ V.∷ _ V.∷ V.[]) ,ᵖ t) = r₁ t
ρ₂ ((_ V.∷ _ V.∷ _ V.∷ V.[]) ,ᵖ t) = r₂ t

-- Monotone: S ≲ T means that T restricts to S.
ρ₀-mono : ∀ {S T} → S ≲ T → ρ₀ S ≤ ρ₀ T
ρ₀-mono {(_ V.∷ _ V.∷ _ V.∷ V.[]) ,ᵖ s} {(_ V.∷ _ V.∷ _ V.∷ V.[]) ,ᵖ t} r = r₀-mono r

-- Multiplicative.
ρ₀-⊗ : ∀ S T → ρ₀ (S ⊠ T) ≡ ρ₀ S * ρ₀ T
ρ₀-⊗ ((_ V.∷ _ V.∷ _ V.∷ V.[]) ,ᵖ s) ((_ V.∷ _ V.∷ _ V.∷ V.[]) ,ᵖ t) = r₀-K s t

ρ₁-⊗ : ∀ S T → ρ₁ (S ⊠ T) ≡ ρ₁ S * ρ₁ T
ρ₁-⊗ ((_ V.∷ _ V.∷ _ V.∷ V.[]) ,ᵖ s) ((_ V.∷ _ V.∷ _ V.∷ V.[]) ,ᵖ t) = r₁-K s t

ρ₂-⊗ : ∀ S T → ρ₂ (S ⊠ T) ≡ ρ₂ S * ρ₂ T
ρ₂-⊗ ((_ V.∷ _ V.∷ _ V.∷ V.[]) ,ᵖ s) ((_ V.∷ _ V.∷ _ V.∷ V.[]) ,ᵖ t) = r₂-K s t

-- Additive (leg 0).
ρ₀-⊞ : ∀ S T → ρ₀ (S ⊞ T) ≡ ρ₀ S + ρ₀ T
ρ₀-⊞ ((_ V.∷ _ V.∷ _ V.∷ V.[]) ,ᵖ s) ((_ V.∷ _ V.∷ _ V.∷ V.[]) ,ᵖ t) =
  trans (r₀-cong {u = _} {v = direct (zip-++ (leg end) (leg (leg end))) s t} (λ x → refl))
        (rank-flatten-direct end (leg end) s t)

-- Additive on legs 1 and 2: the leg permutations commute with the direct sum, because `direct` is
-- act (left z) T + act (right z) U and `act-swap`, `act-rot` commute the action with the permutations.
private
  z₃ : ∀ {a b c a′ b′ c′} → Zip N._+_ (a ∷ b ∷ c ∷ []) (a′ ∷ b′ ∷ c′ ∷ []) _
  z₃ = zip-++ (leg end) (leg (leg end))

  swap-direct : ∀ {a b c a′ b′ c′} (s : Tensor (a ∷ b ∷ c ∷ [])) (t : Tensor (a′ ∷ b′ ∷ c′ ∷ [])) x →
    swap₀₁ (direct z₃ s t) x ≡ direct z₃ (swap₀₁ s) (swap₀₁ t) x
  swap-direct s t x = trans (cong₂ (CommutativeRing._+_ Field) (sym (act-swap (left z₃) s x)) (sym (act-swap (right z₃) t x))) refl

  rot-direct : ∀ {a b c a′ b′ c′} (s : Tensor (a ∷ b ∷ c ∷ [])) (t : Tensor (a′ ∷ b′ ∷ c′ ∷ [])) x →
    rot (direct z₃ s t) x ≡ direct z₃ (rot s) (rot t) x
  rot-direct s t x = trans (cong₂ (CommutativeRing._+_ Field) (sym (act-rot (left z₃) s x)) (sym (act-rot (right z₃) t x))) refl

ρ₁-⊞ : ∀ S T → ρ₁ (S ⊞ T) ≡ ρ₁ S + ρ₁ T
ρ₁-⊞ ((_ V.∷ _ V.∷ _ V.∷ V.[]) ,ᵖ s) ((_ V.∷ _ V.∷ _ V.∷ V.[]) ,ᵖ t) =
  trans (r₀-cong {u = swap₀₁ (direct z₃ s t)} {v = direct z₃ (swap₀₁ s) (swap₀₁ t)} (swap-direct s t))
        (rank-flatten-direct end (leg end) (swap₀₁ s) (swap₀₁ t))

ρ₂-⊞ : ∀ S T → ρ₂ (S ⊞ T) ≡ ρ₂ S + ρ₂ T
ρ₂-⊞ ((_ V.∷ _ V.∷ _ V.∷ V.[]) ,ᵖ s) ((_ V.∷ _ V.∷ _ V.∷ V.[]) ,ᵖ t) =
  trans (r₀-cong {u = rot (direct z₃ s t)} {v = direct z₃ (rot s) (rot t)} (rot-direct s t))
        (rank-flatten-direct end (leg end) (rot s) (rot t))

-- The unit tensor has rank 1 on every leg. `swap₀₁` and `rot` fix the single entry at (0,0,0).
ρ₀-𝟙 : ρ₀ 𝟙ᵀ ≡ 1
ρ₀-𝟙 = r₀-one (𝟏 3) refl

ρ₁-𝟙 : ρ₁ 𝟙ᵀ ≡ 1
ρ₁-𝟙 = r₀-one (swap₀₁ (𝟏 3)) refl

ρ₂-𝟙 : ρ₂ 𝟙ᵀ ≡ 1
ρ₂-𝟙 = r₀-one (rot (𝟏 3)) refl

-- The zero tensor on shape (0,0,0) has the empty flattening factorization (`rank-flatten-zero`).
-- Legs 1 and 2 are the same matrix after `swap₀₁` and `rot`, which preserve the zero entries.
ρ₀-𝟘 : ρ₀ 𝟘ᵀ ≡ 0
ρ₀-𝟘 = trans (r₀-cong {u = tensor 𝟘ᵀ} {v = zeroT} (λ _ → refl))
             (rank-flatten-zero (0 ∷ []) (0 ∷ 0 ∷ []))

ρ₁-𝟘 : ρ₁ 𝟘ᵀ ≡ 0
ρ₁-𝟘 = trans (r₀-cong {u = swap₀₁ (tensor 𝟘ᵀ)} {v = zeroT} (λ _ → refl))
             (rank-flatten-zero (0 ∷ []) (0 ∷ 0 ∷ []))

ρ₂-𝟘 : ρ₂ 𝟘ᵀ ≡ 0
ρ₂-𝟘 = trans (r₀-cong {u = rot (tensor 𝟘ᵀ)} {v = zeroT} (λ _ → refl))
             (rank-flatten-zero (0 ∷ []) (0 ∷ 0 ∷ []))

ρ₁-mono : ∀ {S T} → S ≲ T → ρ₁ S ≤ ρ₁ T
ρ₁-mono {(_ V.∷ _ V.∷ _ V.∷ V.[]) ,ᵖ s} {(_ V.∷ _ V.∷ _ V.∷ V.[]) ,ᵖ t} r = r₁-mono r

ρ₂-mono : ∀ {S T} → S ≲ T → ρ₂ S ≤ ρ₂ T
ρ₂-mono {(_ V.∷ _ V.∷ _ V.∷ V.[]) ,ᵖ s} {(_ V.∷ _ V.∷ _ V.∷ V.[]) ,ᵖ t} r = r₂-mono r
