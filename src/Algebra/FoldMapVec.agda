{-# OPTIONS --safe --without-K #-}
-- Laws of functions on vectors that satisfy the computation rules of foldMap.
--
-- A function h on vectors of every length with  h [] = ε  and  h (x ∷ xs) = g x ∙ h xs  forgets the length: it is the
-- list foldMap of g after `toList` (`via-list`). So the laws of `Algebra.FoldMap` carry over; `unique` and `++-homo`
-- are given here. The standard library's version is `Data.Vec.Effectful.Foldable.foldMap` (`is-foldMap`).
module Algebra.FoldMapVec where

open import Algebra.Bundles using (Monoid)
import Algebra.FoldMap as List
open import Data.Vec.Base using (Vec; []; _∷_; _++_; toList)
import Data.Vec.Effectful.Foldable as Vec
open import Level using (Level; _⊔_)

private variable
  a c ℓ : Level

record IsFoldMapᵛ (M : Monoid c ℓ) {A : Set a} (g : A → Monoid.Carrier M) (h : ∀ {n} → Vec A n → Monoid.Carrier M) :
    Set (a ⊔ c ⊔ ℓ) where
  constructor rules
  open Monoid M
  field
    at-[] : h [] ≈ ε
    at-∷  : ∀ x {n} (xs : Vec A n) → h (x ∷ xs) ≈ g x ∙ h xs

module Laws (M : Monoid c ℓ) {A : Set a} {g : A → Monoid.Carrier M} {h : ∀ {n} → Vec A n → Monoid.Carrier M}
    (f : IsFoldMapᵛ M g h) where
  open Monoid M renaming (trans to _⟨≈⟩_)
  open IsFoldMapᵛ f

  via-list : ∀ {k} → List.IsFoldMap M g k → ∀ {n} (xs : Vec A n) → h xs ≈ k (toList xs)
  via-list l []       = at-[] ⟨≈⟩ sym (List.IsFoldMap.at-[] l)
  via-list l (x ∷ xs) = at-∷ x xs ⟨≈⟩ (∙-congˡ (via-list l xs) ⟨≈⟩ sym (List.IsFoldMap.at-∷ l x (toList xs)))

  unique : ∀ {k : ∀ {n} → Vec A n → Carrier} → IsFoldMapᵛ M g k → ∀ {n} (xs : Vec A n) → h xs ≈ k xs
  unique f′ []       = at-[] ⟨≈⟩ sym (IsFoldMapᵛ.at-[] f′)
  unique f′ (x ∷ xs) = at-∷ x xs ⟨≈⟩ (∙-congˡ (unique f′ xs) ⟨≈⟩ sym (IsFoldMapᵛ.at-∷ f′ x xs))

  is-foldMap : ∀ {n} (xs : Vec A n) → h xs ≈ Vec.foldMap rawMonoid g xs
  is-foldMap = unique {k = Vec.foldMap rawMonoid g} (rules refl λ _ _ → refl)

  ++-homo : ∀ {m n} (xs : Vec A m) (ys : Vec A n) → h (xs ++ ys) ≈ h xs ∙ h ys
  ++-homo []       ys = sym (∙-congʳ at-[] ⟨≈⟩ identityˡ _)
  ++-homo (x ∷ xs) ys = at-∷ x (xs ++ ys) ⟨≈⟩ (∙-congˡ (++-homo xs ys) ⟨≈⟩ (sym (assoc _ _ _) ⟨≈⟩ sym (∙-congʳ (at-∷ x xs))))
