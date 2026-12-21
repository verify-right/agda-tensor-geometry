{-# OPTIONS --safe --without-K #-}
-- A finite reciprocal square, read on ℕ × ℕ by decidable bounds.
--
-- Assumption: Cᵢⱼ * Dᵢⱼ ≈ 1# for every i, j : Fin q. The weight agrees with
-- C and with D at each label (toℕ i, toℕ j). A coordinate that is not
-- strictly below q lies outside {0, …, q − 1}², and both functions are 1#
-- there, so their product is 1# because 1# * 1# ≈ 1#. The bound is the
-- comparison with q. When q = 0 the square is empty and every ℕ × ℕ label
-- is outside.
--
-- Bookkeeping for the filtered expansion in Eto, Theorem 7.8, not the
-- five-leg identity. Context: T. Eto, *The Integers We Thought We Knew*,
-- v1, pp. 33–34, https://hexagonmath.org/pdf/2612.04265v1#page=33 .
open import Algebra.Bundles using (CommutativeRing)
module Arithmetic.SquareFiniteWeight {c ℓ} (R : CommutativeRing c ℓ) where

open CommutativeRing R using (Carrier; _≈_; _*_; 1#; refl; *-identityˡ; reflexive)
open import Data.Nat.Base using (ℕ; _<_)
open import Data.Nat.Properties using (_<?_)
open import Data.Fin.Base using (Fin; toℕ; fromℕ<)
open import Data.Fin.Properties using (toℕ<n; fromℕ<-toℕ)
open import Data.Product.Base using (_×_; _,_)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Empty using (⊥-elim)
open import Relation.Nullary.Negation.Core using (¬_)
open import Relation.Nullary.Decidable.Core using (Dec; yes; no)
open import Relation.Binary.PropositionalEquality using (cong₂)
open import Arithmetic.SquareWeights R using (Weight; entry; inverse)

private
  -- The matrix entry when both coordinates lie strictly below q, and 1# otherwise.
  lookup : ∀ {q} (M : Fin q → Fin q → Carrier) {x y : ℕ} → Dec (x < q) → Dec (y < q) → Carrier
  lookup M (yes x<q) (yes y<q) = M (fromℕ< x<q) (fromℕ< y<q)
  lookup M (yes _)   (no _)    = 1#
  lookup M (no _)    _         = 1#

  at : ∀ {q} (M : Fin q → Fin q → Carrier) (x y : ℕ) → Carrier
  at {q} M x y = lookup M (x <? q) (y <? q)

  lookup-fin : ∀ {q} (M : Fin q → Fin q → Carrier) (i j : Fin q)
               (di : Dec (toℕ i < q)) (dj : Dec (toℕ j < q)) →
               lookup M di dj ≈ M i j
  lookup-fin M i j (yes i<q) (yes j<q) =
    reflexive (cong₂ M (fromℕ<-toℕ i i<q) (fromℕ<-toℕ j j<q))
  lookup-fin M i j (yes _)   (no ¬j) = ⊥-elim (¬j (toℕ<n j))
  lookup-fin M i j (no ¬i)   _       = ⊥-elim (¬i (toℕ<n i))

  lookup-out : ∀ {q} (M : Fin q → Fin q → Carrier) {x y : ℕ}
               (dx : Dec (x < q)) (dy : Dec (y < q)) →
               ¬ (x < q) ⊎ ¬ (y < q) → lookup M dx dy ≈ 1#
  lookup-out M (yes x<q) (yes y<q) (inj₁ ¬x) = ⊥-elim (¬x x<q)
  lookup-out M (yes x<q) (yes y<q) (inj₂ ¬y) = ⊥-elim (¬y y<q)
  lookup-out M (yes _)   (no _)    _         = refl
  lookup-out M (no _)    _         _         = refl

  lookup-product : ∀ {q} (C D : Fin q → Fin q → Carrier)
                   (cd : ∀ i j → C i j * D i j ≈ 1#) {x y : ℕ}
                   (dx : Dec (x < q)) (dy : Dec (y < q)) →
                   lookup C dx dy * lookup D dx dy ≈ 1#
  lookup-product C D cd (yes x<q) (yes y<q) = cd (fromℕ< x<q) (fromℕ< y<q)
  lookup-product C D cd (yes _)   (no _)    = *-identityˡ 1#
  lookup-product C D cd (no _)    _         = *-identityˡ 1#

-- The extension of C and D. Outside the square both components are 1#.
weight : ∀ {q} (C D : Fin q → Fin q → Carrier) →
         (∀ i j → C i j * D i j ≈ 1#) → Weight (ℕ × ℕ)
weight {q} C D cd = record
  { entry     = λ (x , y) → at C x y
  ; inverse   = λ (x , y) → at D x y
  ; *-inverse = λ (x , y) → lookup-product C D cd (x <? q) (y <? q)
  }

-- On Fin q the entry is C.
entry-agrees : ∀ {q} (C D : Fin q → Fin q → Carrier)
               (cd : ∀ i j → C i j * D i j ≈ 1#) (i j : Fin q) →
               entry (weight C D cd) (toℕ i , toℕ j) ≈ C i j
entry-agrees {q} C _ _ i j = lookup-fin C i j (toℕ i <? q) (toℕ j <? q)

-- On Fin q the inverse is D.
inverse-agrees : ∀ {q} (C D : Fin q → Fin q → Carrier)
                 (cd : ∀ i j → C i j * D i j ≈ 1#) (i j : Fin q) →
                 inverse (weight C D cd) (toℕ i , toℕ j) ≈ D i j
inverse-agrees {q} _ D _ i j = lookup-fin D i j (toℕ i <? q) (toℕ j <? q)

-- Either coordinate outside the square forces the entry to 1#.
outside-entry : ∀ {q} (C D : Fin q → Fin q → Carrier)
                (cd : ∀ i j → C i j * D i j ≈ 1#) (x y : ℕ) →
                ¬ (x < q) ⊎ ¬ (y < q) → entry (weight C D cd) (x , y) ≈ 1#
outside-entry {q} C _ _ x y off = lookup-out C (x <? q) (y <? q) off

-- Either coordinate outside the square forces the inverse to 1#.
outside-inverse : ∀ {q} (C D : Fin q → Fin q → Carrier)
                  (cd : ∀ i j → C i j * D i j ≈ 1#) (x y : ℕ) →
                  ¬ (x < q) ⊎ ¬ (y < q) → inverse (weight C D cd) (x , y) ≈ 1#
outside-inverse {q} _ D _ x y off = lookup-out D (x <? q) (y <? q) off

-- q = 0: the square is empty, so the entry is 1# at every label.
empty-entry : ∀ (C D : Fin 0 → Fin 0 → Carrier)
              (cd : ∀ i j → C i j * D i j ≈ 1#) (x y : ℕ) →
              entry (weight C D cd) (x , y) ≈ 1#
empty-entry C D cd x y = outside-entry C D cd x y (inj₁ (λ ()))

-- q = 0: the inverse is 1# at every label.
empty-inverse : ∀ (C D : Fin 0 → Fin 0 → Carrier)
                (cd : ∀ i j → C i j * D i j ≈ 1#) (x y : ℕ) →
                inverse (weight C D cd) (x , y) ≈ 1#
empty-inverse C D cd x y = outside-inverse C D cd x y (inj₁ (λ ()))
