{-# OPTIONS --safe --without-K #-}
-- Eto, The Integers We Thought We Knew, Definition 3.2 (push).
-- https://hexagonmath.org/pdf/2612.04265v1#page=9
module Arithmetic.PlacementPrefix where
import Agda.Primitive
import Data.Fin.Properties

open import Data.Nat.Base using (ℕ; zero; suc; _+_)
open import Data.Fin.Base as F using (Fin; _↑ʳ_)
open import Data.Fin.Subset using (Subset; Nonempty; _∈_)
open import Data.Vec.Base using (there)
open import Data.Product.Base using (∃; _,_; _×_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong)
open import Arithmetic.MaskPrefix using (prefix; reflect-∈)

-- Fix one nonzero shared label tensor family. Only the injective
-- instance of push is assumed. The locations themselves may coincide.
module Transport {p c e} {P : Set p} {C : Set c} (_≈_ : C → C → Set e)
  (δ : ∀ {n} → (Fin n → P) → Subset n → C) where

  Push : Set (p Agda.Primitive.⊔ e)
  Push = ∀ {n m} {x : Fin n → P} {y : Fin m → P} {A : Subset n} {B : Subset m}
    (f : Fin n → Fin m) → (∀ {i j} → f i ≡ f j → i ≡ j) →
    (∀ i → y (f i) ≡ x i) → Nonempty A →
    (∀ {i} → i ∈ A → f i ∈ B) →
    (∀ {j} → j ∈ B → ∃ λ i → i ∈ A × f i ≡ j) → δ y B ≈ δ x A

  inactive : Push → ∀ {n} (k : ℕ) (x : Fin n → P) (y : Fin (k + n) → P)
    (A : Subset n) → Nonempty A → (∀ i → y (k ↑ʳ i) ≡ x i) →
    δ y (prefix k A) ≈ δ x A
  inactive push k x y A h loc = push {x = x} {y} {A} {prefix k A}
    (k ↑ʳ_) (inj k) loc h (reflect-∈ k A _) (cover k A)
    where
    inj : ∀ {n} k {i j : Fin n} → (k ↑ʳ i) ≡ (k ↑ʳ j) → i ≡ j
    inj zero eq = eq
    inj (suc k) eq = inj k (Data.Fin.Properties.suc-injective eq)

    cover : ∀ {n} k (A : Subset n) {j} → j ∈ prefix k A →
      ∃ λ i → i ∈ A × (k ↑ʳ i) ≡ j
    cover zero A {j} h = j , h , refl
    cover (suc k) A (there h) with cover k A h
    ... | i , a , eq = i , a , cong F.suc eq
