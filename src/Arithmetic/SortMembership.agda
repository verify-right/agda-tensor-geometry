{-# OPTIONS --safe --without-K #-}
-- Insertion sort keeps the set of letters of a word: x occurs in `sort v` exactly when x occurs in v.
module Arithmetic.SortMembership where

open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Vec.Base using (Vec; []; _∷_; lookup)
open import Data.Product.Base using (∃; _,_)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Relation.Nullary using (yes; no)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans)
open import Matrix.Determinant.Sign using ()
import Algebra.Bundles
open import Data.Integer.Properties using (+-*-commutativeRing)
open import Matrix.Determinant.Sign +-*-commutativeRing using (insert; sort)
open import Data.Fin.Properties using (_≤?_) renaming (_≟_ to _≟F_)

private variable m d : ℕ

-- x is a letter of v.
Has : ∀ {m d} → Fin m → Vec (Fin m) d → Set
Has x v = ∃ λ i → lookup v i ≡ x

has-cons⇒ : ∀ {x a} {v : Vec (Fin m) d} → Has x (a ∷ v) → x ≡ a ⊎ Has x v
has-cons⇒ (zero , e) = inj₁ (sym e)
has-cons⇒ (suc i , e) = inj₂ (i , e)

has-cons⇐ : ∀ {x a} {v : Vec (Fin m) d} → x ≡ a ⊎ Has x v → Has x (a ∷ v)
has-cons⇐ (inj₁ e) = zero , sym e
has-cons⇐ (inj₂ (i , e)) = suc i , e

insert-has⇒ : ∀ {x} a (v : Vec (Fin m) d) → Has x (insert a v) → x ≡ a ⊎ Has x v
insert-has⇒ a [] h = has-cons⇒ h
insert-has⇒ a (b ∷ v) h with a ≤? b
... | yes _ = has-cons⇒ h
... | no _ with has-cons⇒ h
...   | inj₁ e = inj₂ (zero , sym e)
...   | inj₂ h′ with insert-has⇒ a v h′
...     | inj₁ e = inj₁ e
...     | inj₂ (i , e) = inj₂ (suc i , e)

insert-has⇐ : ∀ {x} a (v : Vec (Fin m) d) → x ≡ a ⊎ Has x v → Has x (insert a v)
insert-has⇐ a [] h = has-cons⇐ h
insert-has⇐ a (b ∷ v) h with a ≤? b
... | yes _ = has-cons⇐ (go h)
  where
  go : ∀ {x} → x ≡ a ⊎ Has x (b ∷ v) → _ ⊎ _
  go (inj₁ e) = inj₁ e
  go (inj₂ h′) = inj₂ h′
... | no _ with h
...   | inj₁ e = has-cons⇐ (inj₂ (insert-has⇐ a v (inj₁ e)))
...   | inj₂ h′ with has-cons⇒ h′
...     | inj₁ e = has-cons⇐ (inj₁ e)
...     | inj₂ h″ = has-cons⇐ (inj₂ (insert-has⇐ a v (inj₂ h″)))

sort-has⇒ : ∀ {x} (v : Vec (Fin m) d) → Has x (sort v) → Has x v
sort-has⇒ [] h = h
sort-has⇒ (a ∷ v) h with insert-has⇒ a (sort v) h
... | inj₁ e = zero , sym e
... | inj₂ h′ with sort-has⇒ v h′
...   | i , e = suc i , e

sort-has⇐ : ∀ {x} (v : Vec (Fin m) d) → Has x v → Has x (sort v)
sort-has⇐ [] h = h
sort-has⇐ (a ∷ v) h with has-cons⇒ h
... | inj₁ e = insert-has⇐ a (sort v) (inj₁ e)
... | inj₂ h′ = insert-has⇐ a (sort v) (inj₂ (sort-has⇐ v h′))
