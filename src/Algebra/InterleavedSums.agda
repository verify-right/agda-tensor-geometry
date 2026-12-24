{-# OPTIONS --safe --without-K #-}
-- Partial sums of interleaved lists.
--
-- Let zs interleave xs and ys. Each partial sum of zs from r ∙ s is a partial sum of xs from r
-- plus a partial sum of ys from s: a prefix of zs interleaves a prefix of xs and a prefix of ys,
-- and ∙ is associative and commutative.
open import Algebra.Structures using (IsCommutativeSemigroup)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; subst)
module Algebra.InterleavedSums {a} {A : Set a} {_∙_ : A → A → A} (sg : IsCommutativeSemigroup _≡_ _∙_) where

open import Data.List.Base using (List; []; _∷_)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Ternary.Interleaving.Propositional using (Interleaving; []; _∷ˡ_; _∷ʳ_; consˡ; consʳ)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.List.Scans.Base using (scanl)
open import Data.Product.Base using (_×_; _,_; ∃₂)
open IsCommutativeSemigroup sg using (assoc; comm)

private
  start : ∀ r xs → r ∈ scanl _∙_ r xs
  start r []      = here refl
  start r (_ ∷ _) = here refl

  swap : ∀ r s e → (r ∙ s) ∙ e ≡ (r ∙ e) ∙ s
  swap r s e = trans (assoc r s e) (trans (cong (r ∙_) (comm s e)) (sym (assoc r e s)))

∈-scanl⁻ : ∀ {xs ys zs} → Interleaving xs ys zs → ∀ r s {v} → v ∈ scanl _∙_ (r ∙ s) zs →
  ∃₂ λ x y → x ∈ scanl _∙_ r xs × y ∈ scanl _∙_ s ys × v ≡ x ∙ y
∈-scanl⁻ []                r s (here refl) = r , s , here refl , here refl , refl
∈-scanl⁻ (consˡ _)         r s (here refl) = r , s , here refl , start s _ , refl
∈-scanl⁻ (consʳ _)         r s (here refl) = r , s , start r _ , here refl , refl
∈-scanl⁻ (_∷ˡ_ {c = e} refl i) r s (there m)
  with x , y , p , q , eq ← ∈-scanl⁻ i (r ∙ e) s (subst (λ t → _ ∈ scanl _∙_ t _) (swap r s e) m)
  = x , y , there p , q , eq
∈-scanl⁻ (_∷ʳ_ {c = e} refl i) r s (there m)
  with x , y , p , q , eq ← ∈-scanl⁻ i r (s ∙ e) (subst (λ t → _ ∈ scanl _∙_ t _) (assoc r s e) m)
  = x , y , p , there q , eq
