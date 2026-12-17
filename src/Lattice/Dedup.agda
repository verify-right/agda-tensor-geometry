{-# OPTIONS --safe --without-K #-}
-- Removing repetitions from a finite list up to a decidable equivalence.
--
-- `dedup xs` keeps x when no later kept element is equivalent to it. Results: every kept element occurs in xs
-- (`dedup-sub`), every element of xs is equivalent to a kept one (`dedup-covers`), and kept elements at distinct
-- positions are inequivalent (`dedup-distinct`, via `lookup`).
open import Relation.Binary.Bundles using (Setoid)
open import Relation.Binary.Definitions using (Decidable)
module Lattice.Dedup {c ℓ} (S : Setoid c ℓ) (_≟_ : Decidable (Setoid._≈_ S)) where

open Setoid S renaming (Carrier to A)
open import Data.List.Base using (List; []; _∷_; length; lookup)
open import Data.List.Relation.Unary.Any using (Any; here; there; any?)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.Fin.Base using (Fin) renaming (zero to f0; suc to fs)
open import Data.Product.Base using (Σ-syntax; _,_; _×_)
open import Relation.Nullary using (yes; no; ¬_)
open import Data.Empty using (⊥-elim)
import Relation.Binary.PropositionalEquality as P

dedup : List A → List A
dedup [] = []
dedup (x ∷ xs) with any? (_≟ x) (dedup xs)
... | yes _ = dedup xs
... | no _ = x ∷ dedup xs

-- Every kept element is an element of the input.
dedup-sub : ∀ xs {y} → y ∈ dedup xs → y ∈ xs
dedup-sub (x ∷ xs) m with any? (_≟ x) (dedup xs)
... | yes _ = there (dedup-sub xs m)
dedup-sub (x ∷ xs) (here P.refl) | no _ = here P.refl
dedup-sub (x ∷ xs) (there m) | no _ = there (dedup-sub xs m)

-- Every input element is equivalent to a kept one.
dedup-covers : ∀ xs {y} → y ∈ xs → Any (_≈ y) (dedup xs)
dedup-covers (x ∷ xs) (here P.refl) with any? (_≟ x) (dedup xs)
... | yes a = a
... | no _ = here refl
dedup-covers (x ∷ xs) (there m) with any? (_≟ x) (dedup xs)
... | yes _ = dedup-covers xs m
... | no _ = there (dedup-covers xs m)

-- Kept elements are pairwise inequivalent.
private
  lookup-any : ∀ (ys : List A) (i : Fin (length ys)) {x} → lookup ys i ≈ x → Any (_≈ x) ys
  lookup-any (y ∷ ys) f0 e = here e
  lookup-any (y ∷ ys) (fs i) e = there (lookup-any ys i e)

dedup-distinct : ∀ xs (i j : Fin (length (dedup xs))) → lookup (dedup xs) i ≈ lookup (dedup xs) j → i P.≡ j
dedup-distinct (x ∷ xs) i j e with any? (_≟ x) (dedup xs)
... | yes _ = dedup-distinct xs i j e
dedup-distinct (x ∷ xs) f0 f0 e | no _ = P.refl
dedup-distinct (x ∷ xs) f0 (fs j) e | no na = ⊥-elim (na (lookup-any (dedup xs) j (sym e)))
dedup-distinct (x ∷ xs) (fs i) f0 e | no na = ⊥-elim (na (lookup-any (dedup xs) i e))
dedup-distinct (x ∷ xs) (fs i) (fs j) e | no _ = P.cong fs (dedup-distinct xs i j e)
