{-# OPTIONS --safe --without-K #-}
-- Eto, The Integers We Thought We Knew, Corollary A.4(c).
-- https://hexagonmath.org/pdf/2612.04265v1#page=44
open import Arithmetic.ConvexSplit using (Point)
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base as F using (Fin)
open import Data.Fin.Subset using (Subset; Nonempty; _∈_; _∪_; ⁅_⁆; inside)
module Arithmetic.HullPrefix {n : ℕ} (x : Fin n → Point)
  (A : Subset n) (anchor : Nonempty A) where

open import Arithmetic.ConvexSites x A anchor
open import Arithmetic.PlacementPrefix
open import Data.Fin.Properties using (suc-injective)
open import Data.List.Base using ([]; _∷_)
open import Data.Product.Base using (∃; _,_; _×_)
open import Data.Vec.Base using (there)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong)

-- The arity size ts computes by recursion on ts. Working directly
-- with original avoids casts along size ts ≡ length ts + n.
inject : ∀ ts {i j} → original ts i ≡ original ts j → i ≡ j
inject [] eq = eq
inject (_ ∷ ts) eq = inject ts (suc-injective eq)

cover : ∀ ts {j} → j ∈ base ts → ∃ λ i → i ∈ A × original ts i ≡ j
cover [] {j} h = j , h , refl
cover (_ ∷ ts) (there h) with cover ts h
... | i , a , e = i , a , cong F.suc e

module Prices {c e} {C : Set c} (_≈_ : C → C → Set e)
  (δ : ∀ {m} → (Fin m → Point) → Subset m → C)
  (push : Transport.Push _≈_ δ)
  (trans : ∀ {a b d} → a ≈ b → b ≈ d → a ≈ d) where

  forget : ∀ ts → δ (place ts) (base ts) ≈ δ x A
  forget ts = push {x = x} {place ts} {A} {base ts} (original ts)
    (inject ts) (preserve ts) anchor (included ts) (cover ts)

  -- Supply ConvexCertificate.Placed.invariant at the enlarged placement.
  compare : ∀ ts → δ (place ts) (base ts ∪ ⁅ root ts ⁆) ≈ δ (place ts) (base ts) →
    δ (place ts) (base ts ∪ ⁅ root ts ⁆) ≈ δ x A
  compare ts inv = trans inv (forget ts)
