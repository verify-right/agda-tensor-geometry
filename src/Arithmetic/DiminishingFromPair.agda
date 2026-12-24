{-# OPTIONS --safe --without-K #-}
-- Diminishing returns (Arithmetic.SubFromDiminishing.Diminishing) from the one-point case.
--
-- `Pair`: for b ∈ C,   w (x ∷ y ∷ C) + w C ≤ w (x ∷ C) + w (y ∷ C),
-- i.e. the increment by x does not grow when y is added to a nonempty list C.
-- Pair implies Diminishing by induction on the list of added points:
-- the increment by x is anti-monotone along C ⊆ y ∷ C, hence along C ⊆ E ++ C, hence along B ⊆ B′.
--
-- For w = half-perimeter of the hull, Pair is the planar fact
--   (⟨x,u⟩ − h_C(u))⁺ ≥ (⟨x,u⟩ − h_{y∷C}(u))⁺   integrated over directions u,
-- see reports/fan-diminishing-identity.py for the exact identity for ℓ¹ and ℓ^∞.
open import Arithmetic.ConvexSplit using (Point)
open import Arithmetic.OrderedGroup using (OrderedAbelianGroup)
open import Level using () renaming (zero to lzero)
module Arithmetic.DiminishingFromPair (G : OrderedAbelianGroup lzero lzero) where

open import Algebra.Solver.CommutativeMonoid (OrderedAbelianGroup.commutativeMonoid G)
open import Arithmetic.SubFromDiminishing G using (Diminishing)
open import Data.List.Base using (List; []; _∷_; _++_)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Membership.Propositional.Properties using (∈-++⁺ˡ; ∈-++⁺ʳ; ∈-++⁻)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Sum.Base using (inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; subst)

open OrderedAbelianGroup G using (_≤_; _+_; ≤-refl; ≤-trans; ≤-reflexive; cancelʳ; +-mono-≤) renaming (Carrier to V)

module _ (w : List Point → V)
  (w-members : ∀ {A B : List Point} → (∀ {y : Point} → y ∈ A → y ∈ B) → (∀ {y : Point} → y ∈ B → y ∈ A) → w A ≡ w B) where

  -- Adding one point y to a nonempty list does not increase the increment by x.
  Pair : Set
  Pair = ∀ {C : List Point} {x y b : Point} → b ∈ C → (w (x ∷ y ∷ C) + w C) ≤ (w (x ∷ C) + w (y ∷ C))

  private
    rearr : ∀ a b c d e f → (a + c) ≤ (d + f) → (d + b) ≤ (e + c) → (a + b) ≤ (e + f)
    rearr a b c d e f h₁ h₂ = cancelʳ {k = c + d}
      (≤-trans (≤-reflexive (solve 6 (λ a b c d _ _ → (a ⊕ b) ⊕ (c ⊕ d) ⊜ (a ⊕ c) ⊕ (d ⊕ b)) refl a b c d e f))
      (≤-trans (+-mono-≤ h₁ h₂)
               (≤-reflexive (solve 6 (λ _ _ c d e f → (d ⊕ f) ⊕ (e ⊕ c) ⊜ (e ⊕ f) ⊕ (c ⊕ d)) refl a b c d e f))))

    step : Pair → ∀ (E : List Point) {B : List Point} {x b : Point} → b ∈ B →
      (w (x ∷ (E ++ B)) + w B) ≤ (w (x ∷ B) + w (E ++ B))
    step pr [] _ = ≤-refl
    step pr (e ∷ E) {B} {x} {b} bB =
      rearr _ _ _ _ _ _ (pr {E ++ B} {x} {e} {b} (∈-++⁺ʳ E bB)) (step pr E bB)

  pair→diminishing : Pair → Diminishing w w-members
  pair→diminishing pr {B} {B′} {x} {b} bB B⊆B′ =
    subst (λ t → (t + w B) ≤ (w (x ∷ B) + w B′)) eₓ
      (subst (λ t → (w (x ∷ (B′ ++ B)) + w B) ≤ (w (x ∷ B) + t)) e (step pr B′ bB))
    where
    to⁻ : ∀ {y : Point} → y ∈ (B′ ++ B) → y ∈ B′
    to⁻ m with ∈-++⁻ B′ m
    ... | inj₁ a = a
    ... | inj₂ i = B⊆B′ i
    e : w (B′ ++ B) ≡ w B′
    e = w-members to⁻ ∈-++⁺ˡ
    fwd : ∀ {y : Point} → y ∈ (x ∷ (B′ ++ B)) → y ∈ (x ∷ B′)
    fwd (here px) = here px
    fwd (there m) = there (to⁻ m)
    bwd : ∀ {y : Point} → y ∈ (x ∷ B′) → y ∈ (x ∷ (B′ ++ B))
    bwd (here px) = here px
    bwd (there m) = there (∈-++⁺ˡ m)
    eₓ : w (x ∷ (B′ ++ B)) ≡ w (x ∷ B′)
    eₓ = w-members fwd bwd
