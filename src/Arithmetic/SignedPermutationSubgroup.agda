{-# OPTIONS --safe --without-K #-}

-- Left translation permutes a subgroup list.
--
-- If H is a duplicate-free list of signed permutations (up to `_≈ₛ_`) that is closed under
-- composition and under right inverses, then for k ∈ H the list (k ∘ h)_{h ∈ H} is a
-- permutation of H.  (Left multiplication by k is injective, and onto H because
-- k ∘ (k⁻¹ ∘ y) = y.)  This is the `H-closed` input of Arithmetic.GarnirAssembly, in the
-- setoid form of Arithmetic.SignedPermutationList.
-- Closure under inverses is assumed: it follows from closure under ∘ for a finite group
-- (k⁻¹ = k^(ord k − 1)), but that argument is not formalized here.
-- Reference: Sagan, The Symmetric Group (2nd ed.), §1.1 (cosets); Lang, Algebra I §5.

module Arithmetic.SignedPermutationSubgroup where

open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
import Data.Fin.Permutation as FP
open import Data.Bool.Base using (_xor_; true; false)
open import Data.Bool.Properties using (xor-assoc)
open import Data.List.Base using (List; map)
open import Data.List.Relation.Unary.Any using (Any)
import Data.List.Relation.Unary.Unique.Setoid as UniqueS
import Data.List.Relation.Binary.Permutation.Setoid as Perm
open import Function.Bundles using (Inverse)
open import Relation.Binary.PropositionalEquality
open import Data.Product.Base using (∃; _×_; _,_)

open import Arithmetic.SignedPermutationAction using (SPerm; _∘ₚ_; idₚ)
open SPerm
open import Arithmetic.SignedPermutationList using (_≈ₛ_; mk≈; SPermSetoid)
open _≈ₛ_
open import Arithmetic.UniqueListPermutation using (map-↭)

module _ {n : ℕ} (H : List (SPerm (Fin n))) (uH : UniqueS.Unique (SPermSetoid n) H) where
  private
    _∈H : SPerm (Fin n) → Set
    x ∈H = Any (x ≈ₛ_) H

  module _
    (∘-closed : ∀ {a b} → a ∈H → b ∈H → (a ∘ₚ b) ∈H)
    (inv : ∀ {a} → a ∈H → ∃ λ b → b ∈H × (a ∘ₚ b) ≈ₛ idₚ)
    where

    left-translation-↭ : ∀ {k} → k ∈H → Perm._↭_ (SPermSetoid n) (map (k ∘ₚ_) H) H
    left-translation-↭ {k} k∈H = map-↭ (SPermSetoid n) (k ∘ₚ_) cong-r cancel uH (λ {x} x∈H → ∘-closed k∈H x∈H) onto
      where
      cong-r : ∀ {x y} → x ≈ₛ y → (k ∘ₚ x) ≈ₛ (k ∘ₚ y)
      cong-r e = mk≈ (λ z → cong (Inverse.to (π k)) (fun≈ e z)) (cong (sign k xor_) (sign≈ e))

      cancel : ∀ {x y} → (k ∘ₚ x) ≈ₛ (k ∘ₚ y) → x ≈ₛ y
      cancel {x} {y} e = mk≈ (λ z → inj-k (fun≈ e z)) (xor-cancel (sign k) (sign x) (sign y) (sign≈ e))
        where
        inj-k : ∀ {a b} → Inverse.to (π k) a ≡ Inverse.to (π k) b → a ≡ b
        inj-k {a} {b} e = trans (sym (FP.inverseˡ (π k))) (trans (cong (FP._⟨$⟩ˡ_ (π k)) e) (FP.inverseˡ (π k)))
        xor-cancel : ∀ a b c → a xor b ≡ a xor c → b ≡ c
        xor-cancel false b c e = e
        xor-cancel true false false _ = refl
        xor-cancel true true  true  _ = refl
        xor-cancel true false true  ()
        xor-cancel true true  false ()

      onto : ∀ {y} → y ∈H → ∃ λ x → x ∈H × (k ∘ₚ x) ≈ₛ y
      onto {y} y∈H with inv k∈H
      ... | k′ , k′∈H , kk′ = (k′ ∘ₚ y) , ∘-closed k′∈H y∈H ,
            mk≈ (λ z → trans (fun≈ kk′ (Inverse.to (π y) z)) refl)
                (trans (sym (xor-assoc (sign k) (sign k′) (sign y)))
                       (cong (_xor sign y) (sign≈ kk′)))
