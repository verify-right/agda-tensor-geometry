{-# OPTIONS --safe --without-K #-}
-- Submodularity `Sub` of Arithmetic.ListPriceFromStep from diminishing returns.
--
-- For w : List Point → V invariant under change of members, the hypothesis
--   Diminishing: B ⊆ B′, B nonempty  ⟹  w (x ∷ B′) + w B ≤ w (x ∷ B) + w B′
-- (the increment of w by x is anti-monotone in the base list) implies
--   Sub: w (A ++ B) + w I ≤ w A + w B   for I = A ∩ B ≠ ∅.
-- Proof: induction on A; each element n of A adds one instance of Diminishing
-- (with the bases N ++ I ⊆ N ++ B) to the induction hypothesis, and the common terms cancel.
--
-- Diminishing for w = half-perimeter of the convex hull is the discrete form of
--   per K = ∫ h_K(θ) dθ   and   per conv(K ∪ x) − per K = ∫ (⟨x,u⟩ − h_K(u))⁺ dθ,
-- which is anti-monotone in K because h_K ≤ h_K′ for K ⊆ K′. It is not proved here.
-- Numerical evidence (exact ℚ points, ℓ¹, ℓ^∞, Euclid): reports/fan-diminishing-test.py.
open import Arithmetic.ConvexSplit using (Point)
open import Arithmetic.OrderedGroup using (OrderedAbelianGroup)
open import Level using () renaming (zero to lzero)
module Arithmetic.SubFromDiminishing (G : OrderedAbelianGroup lzero lzero) where

open import Algebra.Solver.CommutativeMonoid (OrderedAbelianGroup.commutativeMonoid G)
open import Data.List.Base using (List; []; _∷_; _++_)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Membership.Propositional.Properties using (∈-++⁺ˡ; ∈-++⁺ʳ; ∈-++⁻)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Product.Base using (_×_; _,_)
open import Data.Sum.Base using (inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; subst)

open OrderedAbelianGroup G using (_≤_; _+_; ≤-refl; ≤-trans; ≤-reflexive; cancelʳ; +-mono-≤) renaming (Carrier to V)

module _ (w : List Point → V)
  (w-members : ∀ {A B : List Point} → (∀ {y : Point} → y ∈ A → y ∈ B) → (∀ {y : Point} → y ∈ B → y ∈ A) → w A ≡ w B) where

  Diminishing : Set
  Diminishing = ∀ {B B′ : List Point} {x : Point} {b : Point} → b ∈ B → (∀ {y : Point} → y ∈ B → y ∈ B′) →
    (w (x ∷ B′) + w B) ≤ (w (x ∷ B) + w B′)

  private
    -- Reassociation of the six-term sum of the induction step.
    rearr : ∀ a b c d e f → ((a + b) + (c + d)) ≤ ((e + c) + (b + f)) → (a + d) ≤ (e + f)
    rearr a b c d e f h = cancelʳ {k = b + c}
      (≤-trans (≤-reflexive (solve 6 (λ a b c d _ _ → (a ⊕ d) ⊕ (b ⊕ c) ⊜ (a ⊕ b) ⊕ (c ⊕ d)) refl a b c d e f))
      (≤-trans h (≤-reflexive (solve 6 (λ _ b c _ e f → (e ⊕ c) ⊕ (b ⊕ f) ⊜ (e ⊕ f) ⊕ (b ⊕ c)) refl a b c d e f))))

    -- For I ⊆ B nonempty:  w (N ++ B) + w I ≤ w (N ++ I) + w B.
    step : Diminishing → ∀ (N : List Point) {B I : List Point} {b : Point} → b ∈ I → (∀ {y : Point} → y ∈ I → y ∈ B) →
      (w (N ++ B) + w I) ≤ (w (N ++ I) + w B)
    step dim [] _ _ = ≤-reflexive (OrderedAbelianGroup.+-comm G _ _)
    step dim (n ∷ N) {B} {I} {b} bI IB = rearr _ _ _ _ _ _
      (+-mono-≤ (dim {N ++ I} {N ++ B} {n} {b} (∈-++⁺ʳ N bI) sub) (step dim N bI IB))
      where
      sub : ∀ {y : Point} → y ∈ (N ++ I) → y ∈ (N ++ B)
      sub m with ∈-++⁻ N m
      ... | inj₁ a = ∈-++⁺ˡ a
      ... | inj₂ i = ∈-++⁺ʳ N (IB i)

  -- Diminishing returns imply submodularity.
  sub-from-diminishing : Diminishing →
    ∀ {A B I : List Point} {x : Point} → x ∈ I → (∀ {y : Point} → y ∈ I → y ∈ A × y ∈ B) → (∀ {y : Point} → y ∈ A → y ∈ B → y ∈ I) →
    (w (A ++ B) + w I) ≤ (w A + w B)
  sub-from-diminishing dim {A} {B} {I} xI I⊆AB _ =
    subst (λ t → (w (A ++ B) + w I) ≤ (t + w B)) (w-members to⁻ to⁺)
      (step dim A xI (λ i → proj₂′ (I⊆AB i)))
    where
    proj₂′ : ∀ {A B : Set} → A × B → B
    proj₂′ (_ , b) = b
    to⁻ : ∀ {y : Point} → y ∈ (A ++ I) → y ∈ A
    to⁻ m with ∈-++⁻ A m
    ... | inj₁ a = a
    ... | inj₂ i = let (a , _) = I⊆AB i in a
    to⁺ : ∀ {y : Point} → y ∈ A → y ∈ (A ++ I)
    to⁺ = ∈-++⁺ˡ
