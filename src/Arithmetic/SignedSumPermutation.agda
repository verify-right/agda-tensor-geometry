{-# OPTIONS --safe --without-K #-}

-- Signed sums over lists: permutation of the list, and the action of one endomorphism.
--
-- (1) signed-sum depends only on the list up to permutation (↭), since M is commutative.  This is
--     Arithmetic.SignedSumSetoid.signed-sum-↭ₛ for equal, not only pointwise equal, endomorphisms.
-- (2) column-sum C P v₀ = Σ_{c∈C} sgn c · N (c v₀), with N the signed sum over P.
-- (3) k (Σ_{c∈C} sgn c · c v₀) = sgn k · Σ_{c∈C} sgn(kc) · kc v₀  (`fun-signed-sum`).
-- The vanishing of (2) and the eigenvector property from (3) are in Arithmetic.GarnirAssemblySetoid.
-- References: James, LNM 682, §7–8; Fulton, Young Tableaux, §7.4.

module Arithmetic.SignedSumPermutation where

open import Algebra.Bundles using (AbelianGroup)
open import Data.List.Base using (List; []; _∷_; map)
import Data.List.Relation.Binary.Permutation.Propositional as P
open P using (_↭_)
open import Relation.Binary.Bundles using (Setoid)
open import Arithmetic.SignedEndomorphismSum using (module Signed)
open import Arithmetic.SignedSumSetoid using (SEndSetoid; signed-sum-↭ₛ)
import Algebra.Properties.Group as GroupProps

module _ {c ℓ} (V : AbelianGroup c ℓ) where
  open AbelianGroup V renaming (Carrier to M)
  open GroupProps group
  open Signed V
  open SEnd
  open import Relation.Binary.Reasoning.Setoid setoid

  -- (1)
  signed-sum-↭ : ∀ {xs ys} → xs ↭ ys → ∀ v → signed-sum xs v ≈ signed-sum ys v
  signed-sum-↭ p = signed-sum-↭ₛ V (P.↭⇒↭ₛ′ (Setoid.isEquivalence (SEndSetoid V)) p)

  -- (2)
  -- Σ_{c ∈ C} sgn c · N (c v₀)
  column-sum : List SEnd → List SEnd → M → M
  column-sum []      P v₀ = ε
  column-sum (k ∷ C) P v₀ = sg (sgn k) (signed-sum P (fun k v₀)) ∙ column-sum C P v₀

  -- (3)
  fun-term : ∀ k c v → fun k (term c v) ≈ sg (sgn k) (term (k ∘ c) v)
  fun-term k c v = begin
    fun k (sg (sgn c) (fun c v))            ≈⟨ fun-sg k (sgn c) _ ⟩
    sg (sgn c) (fun k (fun c v))            ≈⟨ sym (sg-sg (sgn k) _) ⟩
    sg (sgn k) (sg (sgn k) (sg (sgn c) (fun k (fun c v))))  ≈⟨ sg-cong (sgn k) (sym (sg-xor (sgn k) (sgn c) _)) ⟩
    sg (sgn k) (term (k ∘ c) v)             ∎

  fun-signed-sum : ∀ k C v → fun k (signed-sum C v) ≈ sg (sgn k) (signed-sum (map (k ∘_) C) v)
  fun-signed-sum k []      v = trans (fun-ε k) (sym (sg-ε (sgn k)))
  fun-signed-sum k (c ∷ C) v = begin
    fun k (term c v ∙ signed-sum C v)
      ≈⟨ fun-∙ k _ _ ⟩
    fun k (term c v) ∙ fun k (signed-sum C v)
      ≈⟨ ∙-cong (fun-term k c v) (fun-signed-sum k C v) ⟩
    sg (sgn k) (term (k ∘ c) v) ∙ sg (sgn k) (signed-sum (map (k ∘_) C) v)
      ≈⟨ sym (sg-∙ (sgn k) _ _) ⟩
    sg (sgn k) (term (k ∘ c) v ∙ signed-sum (map (k ∘_) C) v)  ∎
