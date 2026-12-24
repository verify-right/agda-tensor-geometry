{-# OPTIONS --safe --without-K #-}
-- A price on lists that is monotone under adding one point is a `ListPrice`.
--
-- For any w : List Point → V that is hull-invariant and 0 on points,
--   grows follows from the one-point step `AddPoint`:  w A ≤ w (x ∷ A);
--   sub is the hypothesis `Sub`.
-- Used for w = wList (Arithmetic.WListPrice); stated for an arbitrary w so that
-- no hull polygon is unfolded during checking.
open import Arithmetic.ConvexSplit using (Point)
open import Arithmetic.OrderedGroup using (OrderedAbelianGroup)
open import Level using () renaming (zero to lzero)
module Arithmetic.ListPriceFromStep (G : OrderedAbelianGroup lzero lzero) where

open import Arithmetic.EdgeCutGeometry using (hull-sub)
open import Arithmetic.ListPrice G using (ListPrice)
open import Arithmetic.PlanarHull using (InHull)
open import Data.List.Base using (List; []; _∷_; _++_)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Membership.Propositional.Properties using (∈-++⁺ˡ; ∈-++⁺ʳ; ∈-++⁻)
open import Data.List.Properties using (++-identityʳ)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Product.Base using (_×_; _,_)
open import Data.Sum.Base using (inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; subst)

open OrderedAbelianGroup G using (_≤_; _+_; 0#; ≤-refl; ≤-trans) renaming (Carrier to V)

module _ (w : List Point → V)
  (w-hull : ∀ {A B : List Point} → (∀ {x : Point} → InHull A x → InHull B x) → (∀ {x : Point} → InHull B x → InHull A x) → w A ≡ w B)
  (w-point : ∀ x → w (x ∷ []) ≡ 0#) where

  w-members : ∀ {A B : List Point} → (∀ {y : Point} → y ∈ A → y ∈ B) → (∀ {y : Point} → y ∈ B → y ∈ A) → w A ≡ w B
  w-members f g = w-hull (hull-sub f) (hull-sub g)

  AddPoint : Set
  AddPoint = ∀ (x : Point) (A : List Point) → w A ≤ w (x ∷ A)

  Sub : Set
  Sub = ∀ {A B I : List Point} {x : Point} → x ∈ I → (∀ {y : Point} → y ∈ I → y ∈ A × y ∈ B) → (∀ {y : Point} → y ∈ A → y ∈ B → y ∈ I) →
    (w (A ++ B) + w I) ≤ (w A + w B)

  private
    -- b ∷ (A ++ B) and A ++ b ∷ B have the same members.
    shift⁺ : ∀ {y : Point} (A : List Point) (b : Point) (B : List Point) → y ∈ (A ++ b ∷ B) → y ∈ (b ∷ (A ++ B))
    shift⁺ A b B m with ∈-++⁻ A m
    ... | inj₁ a = there (∈-++⁺ˡ a)
    ... | inj₂ (here e) = here e
    ... | inj₂ (there r) = there (∈-++⁺ʳ A r)

    shift⁻ : ∀ {y : Point} (A : List Point) (b : Point) (B : List Point) → y ∈ (b ∷ (A ++ B)) → y ∈ (A ++ b ∷ B)
    shift⁻ A b B (here e) = ∈-++⁺ʳ A (here e)
    shift⁻ A b B (there m) with ∈-++⁻ A m
    ... | inj₁ a = ∈-++⁺ˡ a
    ... | inj₂ r = ∈-++⁺ʳ A (there r)

    grow-++ : AddPoint → ∀ (A B : List Point) → w A ≤ w (A ++ B)
    grow-++ ap A [] = subst (λ t → w A ≤ w t) (sym (++-identityʳ A)) ≤-refl
    grow-++ ap A (b ∷ B) = ≤-trans (grow-++ ap A B)
      (≤-trans (ap b (A ++ B)) (subst (λ t → w (b ∷ (A ++ B)) ≤ t) (w-members (shift⁻ A b B) (shift⁺ A b B)) ≤-refl))

  -- grows follows from the one-point step.
  grows : AddPoint → ∀ {A B : List Point} {x : Point} → x ∈ A → (∀ {y : Point} → y ∈ A → y ∈ B) → w A ≤ w B
  grows ap {A} {B} _ AB = subst (w A ≤_) (w-members to⁻ to⁺) (grow-++ ap A B)
    where
    to⁻ : ∀ {y : Point} → y ∈ (A ++ B) → y ∈ B
    to⁻ m with ∈-++⁻ A m
    ... | inj₁ a = AB a
    ... | inj₂ b = b
    to⁺ : ∀ {y : Point} → y ∈ B → y ∈ (A ++ B)
    to⁺ = ∈-++⁺ʳ A


  step-ListPrice : AddPoint → Sub → ListPrice w
  step-ListPrice ap sb = record { hull-inv = w-hull ; point = w-point ; grows = grows ap ; sub = sb }
