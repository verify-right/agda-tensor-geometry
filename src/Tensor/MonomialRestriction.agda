{-# OPTIONS --safe --without-K #-}
-- A universal price inequality gives a one-copy matrix restriction.
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
module Tensor.MonomialRestriction {q : ℕ}
  {_⊕_ _⊗_ : Fin q → Fin q → Fin q} {⊖_ : Fin q → Fin q} {𝟘 𝟙 : Fin q}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (nontrivial : 𝟙 ≢ 𝟘) where

open import Tensor.CutRestrictionSemiring isField inverse nontrivial using (Mat; ρ; _≲_; ≲-ρ; ρ-≲)
open import Tensor.CutGrowth using (root-mono)
open import Arithmetic.MonomialCone
open import Arithmetic.MonomialDuality
open import Data.Nat.Base using (zero; suc; _*_; _^_; _≤_; NonZero)
import Data.Nat.Properties as N
open import Data.List.Base using (List)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.Product.Base using (_,_)
open import Relation.Binary.PropositionalEquality using (sym; trans; cong; subst₂)

module _ {d : ℕ} (S : List (Rule d)) (A : Word d → Mat)
  (one : ρ (A unit) ≡ 1)
  (mul : ∀ x y → ρ (A (x ∙ y)) ≡ ρ (A x) * ρ (A y))
  (positive : ∀ x → NonZero (ρ (A x)))
  (given-maps : ∀ {x y} → (x , y) ∈ S → A x ≲ A y) where

  private
    r = λ x → ρ (A x)

    mono : ∀ {x y} → Le S x y → r x ≤ r y
    mono id = N.≤-refl
    mono (rule m) = ≲-ρ _ _ (given-maps m)
    mono (chain f g) = N.≤-trans (mono f) (mono g)
    mono (product {x} {y} {u} {v} f g) =
      subst₂ _≤_ (sym (mul x u)) (sym (mul y v)) (N.*-mono-≤ (mono f) (mono g))

    factor : ∀ c n x → r (c ∙ power n x) ≡ r c * r x ^ n
    factor c zero x = trans (mul c unit) (cong (r c *_) one)
    factor c (suc n) x = trans (mul c (x ∙ power n x)) (cong (r c *_) (factor x n x))

  restrict : ∀ x y → Universal S x y → A x ≲ A y
  restrict x y h with complete {S = S} {x} {y} h
  ... | k , c , p = ρ-≲ (A x) (A y) (root-mono k (r x) (r y)
    (N.*-cancelˡ-≤ (r c) {{positive c}}
      (subst₂ _≤_ (factor c (suc k) x) (factor c (suc k) y) (mono p))))
