{-# OPTIONS --safe --without-K #-}

-- Signed sums over lists up to permutation, and the general Garnir ingredients.
--
-- (1) signed-sum depends only on the list up to permutation (↭), since M is commutative.
-- (2) N-vanishes-general.  Let C be the column group list, v₀ the class of the tabloid of t,
--     and P the list of all of S_{A∪B}.  If for every c ∈ C some odd τ fixes the tabloid
--     {c t} = c v₀ and P is a rearrangement of Q ∪ Qτ, then  Σ_{c∈C} sgn c · N (c v₀) = 0.
--     (Fixed-point hypothesis form: the pigeonhole of Arithmetic.GarnirPigeonhole supplies τ.)
-- (3) k e_t = sgn k · e_t.  For e = Σ_{c∈C} sgn c · c v₀ and k with  k·C  a rearrangement of C
--     (e.g. C a group containing k), fun k e ≈ sgn k · e.  Hence the elements of a list H
--     with this property all satisfy Acts-by-sign at e, the hypothesis of garnir-vanishing.
-- References: James, LNM 682, §7–8; Fulton, Young Tableaux, §7.4.

module Arithmetic.SignedSumPermutation where

open import Algebra.Bundles using (AbelianGroup)
open import Data.Bool.Base using (Bool; true; false; _xor_)
open import Data.List.Base using (List; []; _∷_; map)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
import Data.List.Relation.Binary.Permutation.Propositional as P
open P using (_↭_)
open import Data.Product.Base using (∃; _×_; _,_)
open import Relation.Binary.PropositionalEquality using (_≡_)
open import Level using (_⊔_)
open import Arithmetic.SignedEndomorphismSum using (module Signed)
open import Arithmetic.SignedTranspositionCancellation using (_∪τ_; cancel-∪τ)
import Algebra.Properties.Group as GroupProps

module _ {c ℓ} (V : AbelianGroup c ℓ) where
  open AbelianGroup V renaming (Carrier to M)
  open GroupProps group
  open Signed V
  open SEnd
  open import Relation.Binary.Reasoning.Setoid setoid

  -- (1)
  signed-sum-↭ : ∀ {xs ys} → xs ↭ ys → ∀ v → signed-sum xs v ≈ signed-sum ys v
  signed-sum-↭ P.refl v = refl
  signed-sum-↭ (P.prep x p) v = ∙-cong refl (signed-sum-↭ p v)
  signed-sum-↭ (P.swap {xs} {ys} x y p) v = begin
    term x v ∙ (term y v ∙ signed-sum xs v)  ≈⟨ ∙-cong refl (∙-cong refl (signed-sum-↭ p v)) ⟩
    term x v ∙ (term y v ∙ signed-sum ys v)  ≈⟨ sym (assoc _ _ _) ⟩
    (term x v ∙ term y v) ∙ signed-sum ys v  ≈⟨ ∙-cong (comm _ _) refl ⟩
    (term y v ∙ term x v) ∙ signed-sum ys v  ≈⟨ assoc _ _ _ ⟩
    term y v ∙ (term x v ∙ signed-sum ys v)  ∎
  signed-sum-↭ (P.trans p q) v = trans (signed-sum-↭ p v) (signed-sum-↭ q v)

  -- (2) hypothesis for one column element c: a transposition fixing c v₀ and P ↭ Q ∪ Qτ
  Pairable : List SEnd → M → Set (c ⊔ ℓ)
  Pairable P w = ∃ λ τ → ∃ λ Q → sgn τ ≡ true × fun τ w ≈ w × P ↭ _∪τ_ V Q τ

  N-vanishes-at : ∀ P w → Pairable P w → signed-sum P w ≈ ε
  N-vanishes-at P w (τ , Q , odd , fix , perm) =
    trans (signed-sum-↭ perm w) (cancel-∪τ V Q τ w odd fix)

  -- Σ_{c ∈ C} sgn c · N (c v₀)
  column-sum : List SEnd → List SEnd → M → M
  column-sum []      P v₀ = ε
  column-sum (k ∷ C) P v₀ = sg (sgn k) (signed-sum P (fun k v₀)) ∙ column-sum C P v₀

  N-vanishes-general : ∀ C P v₀ → All (λ k → Pairable P (fun k v₀)) C → column-sum C P v₀ ≈ ε
  N-vanishes-general []      P v₀ []       = refl
  N-vanishes-general (k ∷ C) P v₀ (a ∷ as) =
    trans (∙-cong (trans (sg-cong (sgn k) (N-vanishes-at P _ a)) (sg-ε (sgn k)))
                  (N-vanishes-general C P v₀ as))
          (identityˡ ε)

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

  -- e = Σ_{c∈C} sgn c · c v₀;  if k·C ↭ C then k e = sgn k · e
  acts-by-sign-column : ∀ k C v₀ → map (k ∘_) C ↭ C → Acts-by-sign k (signed-sum C v₀)
  acts-by-sign-column k C v₀ perm =
    trans (fun-signed-sum k C v₀) (sg-cong (sgn k) (signed-sum-↭ perm v₀))

  acts-by-sign-list : ∀ H C v₀ → All (λ k → map (k ∘_) C ↭ C) H →
                      All (λ k → Acts-by-sign k (signed-sum C v₀)) H
  acts-by-sign-list []      C v₀ []       = []
  acts-by-sign-list (k ∷ H) C v₀ (p ∷ ps) = acts-by-sign-column k C v₀ p ∷ acts-by-sign-list H C v₀ ps
