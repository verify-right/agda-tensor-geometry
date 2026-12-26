{-# OPTIONS --safe --without-K #-}
-- The permutation action on words is a (right) action: composition and identity.
--
-- A permutation p of the d positions acts on words by (p·w)ᵢ = w_{p i} (`Tensor.WordBasis.act`).
-- Composing, (p·(q·w))ᵢ = (q·w)_{p i} = w_{q (p i)}, so p·(q·w) = (p ∘ₚ q)·w where the positions
-- of p ∘ₚ q are `i ↦ q (p i)`. This is the law needed to read σ·v_τ = v_{σ∘τ} for Specht-type vectors
-- v_τ = v ∘ (τ·). Elementary; no source beyond the definition of the action.
module Tensor.WordActionCompose where

open import Data.Nat.Base using (ℕ)
open import Data.Vec.Base using (lookup; tabulate)
open import Data.Vec.Properties using (lookup∘tabulate; tabulate-cong; tabulate∘lookup)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong)
open import Tensor.WordBasis using (Word; Perm; act)

-- act (p ∘ₚ q) = act p ∘ act q
infixr 9 _∘ₚ_
_∘ₚ_ : ∀ {d} → Perm d → Perm d → Perm d
p ∘ₚ q = record
  { π = λ i → Q.π (P.π i) ; π⁻¹ = λ j → P.π⁻¹ (Q.π⁻¹ j)
  ; π⁻¹π = λ i → trans (cong P.π⁻¹ (Q.π⁻¹π (P.π i))) (P.π⁻¹π i)
  ; ππ⁻¹ = λ j → trans (cong Q.π (P.ππ⁻¹ (Q.π⁻¹ j))) (Q.ππ⁻¹ j) }
  where module P = Perm p; module Q = Perm q

idₚ : ∀ {d} → Perm d
idₚ = record { π = λ i → i ; π⁻¹ = λ i → i ; π⁻¹π = λ _ → refl ; ππ⁻¹ = λ _ → refl }

act-∘ : ∀ {a d} (p q : Perm d) (w : Word a d) → act p (act q w) ≡ act (p ∘ₚ q) w
act-∘ p q w = tabulate-cong λ i → lookup∘tabulate (λ j → lookup w (Perm.π q j)) (Perm.π p i)

act-id : ∀ {a d} (w : Word a d) → act idₚ w ≡ w
act-id w = tabulate∘lookup w
