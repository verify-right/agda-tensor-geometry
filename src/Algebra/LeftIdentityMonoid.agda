{-# OPTIONS --safe --without-K #-}
-- A semigroup with a left identity e is a monoid up to the equality  x ~ y  iff  x ∙ e = y ∙ e.
--
-- Only e ∙ x = x is assumed. The right identity can fail, but x ∙ e ~ x always holds, because e ∙ e = e. Elements with
-- x ∙ e = x are called settled. On settled elements ~ is the original equality (`settled⇒≈`), and every product ending
-- in a settled element is settled (`∙-settled`).
--
-- So a function on lists with  h [] = e  and  h (x ∷ xs) = g x ∙ h xs  is a foldMap into this monoid (`isFoldMap`), and
-- all its values are settled (`h-settled`). Laws of `Algebra.FoldMap` proved up to ~ therefore hold up to =.
--
-- Example: resource profiles (`Algebra.ResourceComposition`), where x ∙ e raises the peak to at least the retained amount.
open import Algebra.Bundles using (Semigroup; Monoid)
module Algebra.LeftIdentityMonoid {c ℓ} (S : Semigroup c ℓ) (let open Semigroup S)
  (e : Carrier) (identityˡ : ∀ x → e ∙ x ≈ x) where

open import Algebra.FoldMap using (IsFoldMap; rules)
open import Data.List.Base using (List; []; _∷_)
open import Data.Product.Base using (_,_)
open import Relation.Binary.Structures using (IsEquivalence)

infix 4 _~_
_~_ : Carrier → Carrier → Set ℓ
x ~ y = x ∙ e ≈ y ∙ e

private
  -- An element followed by e can be used in place of the element, if another factor follows.
  absorb : ∀ x y → (x ∙ e) ∙ y ≈ x ∙ y
  absorb x y = trans (assoc x e y) (∙-congˡ (identityˡ y))

  ~-cong : ∀ {x x′ y y′} → x ~ x′ → y ~ y′ → x ∙ y ~ x′ ∙ y′
  ~-cong {x} {x′} {y} {y′} p q = trans (assoc x y e) (trans (∙-congˡ q) (trans (sym (absorb x _))
    (trans (∙-congʳ p) (trans (absorb x′ _) (sym (assoc x′ y′ e))))))

monoid : Monoid c ℓ
monoid = record { Carrier = Carrier ; _≈_ = _~_ ; _∙_ = _∙_ ; ε = e ; isMonoid = record
  { isSemigroup = record
    { isMagma = record { isEquivalence = record { refl = refl ; sym = sym ; trans = trans } ; ∙-cong = ~-cong }
    ; assoc = λ x y z → ∙-congʳ (assoc x y z) }
  ; identity = (λ x → ∙-congʳ (identityˡ x)) , (λ x → absorb x e) } }

Settled : Carrier → Set ℓ
Settled x = x ∙ e ≈ x

settled⇒≈ : ∀ {x y} → Settled x → Settled y → x ~ y → x ≈ y
settled⇒≈ sx sy p = trans (sym sx) (trans p sy)

e-settled : Settled e
e-settled = identityˡ e

∙-settled : ∀ x {y} → Settled y → Settled (x ∙ y)
∙-settled x {y} sy = trans (assoc x y e) (∙-congˡ sy)

module _ {a} {A : Set a} {g : A → Carrier} {h : List A → Carrier}
  (at-[] : h [] ≈ e) (at-∷ : ∀ x xs → h (x ∷ xs) ≈ g x ∙ h xs) where

  isFoldMap : IsFoldMap monoid g h
  isFoldMap = rules (∙-congʳ at-[]) (λ x xs → ∙-congʳ (at-∷ x xs))

  h-settled : ∀ xs → Settled (h xs)
  h-settled []       = trans (∙-congʳ at-[]) (trans e-settled (sym at-[]))
  h-settled (x ∷ xs) = trans (∙-congʳ (at-∷ x xs)) (trans (∙-settled (g x) (h-settled xs)) (sym (at-∷ x xs)))
