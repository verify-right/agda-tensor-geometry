{-# OPTIONS --safe --without-K #-}

-- Right translation permutes a subgroup list.
--
-- Mirror of Arithmetic.SignedPermutationSubgroup.left-translation-↭.  Let H be a duplicate-free
-- list of signed permutations (up to `_≈ₛ_`), closed under composition and under left inverses
-- (b ∘ a ≈ id).  Then for k ∈ H the list (h ∘ k)_{h ∈ H} is a permutation of H: right
-- multiplication by k is injective, and onto H because (y ∘ k′) ∘ k = y ∘ (k′ ∘ k) = y.
-- Used for e_{pos∘σ} in Arithmetic.PolytabloidColumnSign (column group acts on the right).
-- Reference: Sagan, The Symmetric Group (2nd ed.), §1.1 (cosets); Lang, Algebra I §5.

module Arithmetic.RightTranslationClosed where

open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
import Data.Fin.Permutation as FP
open import Data.Bool.Base using (_xor_; true; false)
open import Data.Bool.Properties using (xor-assoc; xor-identityʳ)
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
    (inv : ∀ {a} → a ∈H → ∃ λ b → b ∈H × (b ∘ₚ a) ≈ₛ idₚ)
    where

    right-translation-↭ : ∀ {k} → k ∈H → Perm._↭_ (SPermSetoid n) (map (_∘ₚ k) H) H
    right-translation-↭ {k} k∈H = map-↭ (SPermSetoid n) (_∘ₚ k) cong-l cancel uH (λ {x} x∈H → ∘-closed x∈H k∈H) onto
      where
      cong-l : ∀ {x y} → x ≈ₛ y → (x ∘ₚ k) ≈ₛ (y ∘ₚ k)
      cong-l e = mk≈ (λ z → fun≈ e (Inverse.to (π k) z)) (cong (_xor sign k) (sign≈ e))

      cancel : ∀ {x y} → (x ∘ₚ k) ≈ₛ (y ∘ₚ k) → x ≈ₛ y
      cancel {x} {y} e = mk≈ pt (xor-cancel (sign x) (sign y) (sign k) (sign≈ e))
        where
        pt : ∀ w → Inverse.to (π x) w ≡ Inverse.to (π y) w
        pt w = trans (cong (Inverse.to (π x)) (sym (FP.inverseʳ (π k))))
                 (trans (fun≈ e (FP._⟨$⟩ˡ_ (π k) w))
                        (cong (Inverse.to (π y)) (FP.inverseʳ (π k))))
        xor-cancel : ∀ a b c → a xor c ≡ b xor c → a ≡ b
        xor-cancel a b false e = trans (sym (xor-identityʳ a)) (trans e (xor-identityʳ b))
        xor-cancel false false true _ = refl
        xor-cancel true  true  true _ = refl
        xor-cancel false true  true ()
        xor-cancel true  false true ()

      onto : ∀ {y} → y ∈H → ∃ λ x → x ∈H × (x ∘ₚ k) ≈ₛ y
      onto {y} y∈H with inv k∈H
      ... | k′ , k′∈H , k′k = (y ∘ₚ k′) , ∘-closed y∈H k′∈H ,
            mk≈ (λ z → cong (Inverse.to (π y)) (fun≈ k′k z))
                (trans (xor-assoc (sign y) (sign k′) (sign k))
                  (trans (cong (sign y xor_) (sign≈ k′k)) (xor-identityʳ (sign y))))
