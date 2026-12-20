{-# OPTIONS --safe --without-K #-}
-- Eto, The Integers We Thought We Knew, Corollary A.4(c).
-- https://hexagonmath.org/pdf/2612.04265v1#page=44
open import Arithmetic.ConvexSplit using (Point)
open import Data.Nat.Base using (ℕ; suc)
open import Data.Fin.Base as F using (Fin)
open import Data.Fin.Subset using (Subset; Nonempty; _∈_; _∪_; ⁅_⁆; inside)
module Arithmetic.HullForget {n : ℕ} (x : Fin n → Point)
  (A : Subset n) (anchor : Nonempty A) where

open import Arithmetic.ConvexSites x A anchor
open import Arithmetic.HullPrefix x A anchor
open import Arithmetic.PlacementPrefix
open import Data.Fin.Properties using (suc-injective)
open import Data.Fin.Subset.Properties using (∪-identityʳ)
open import Data.List.Base using (List; _∷_)
open import Data.Product.Base using (∃; _,_; _×_)
open import Data.Vec.Base using (_∷_; here; there)
open import Data.Rational.Base using (1ℚ)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong; subst)

adjoin : Point → Fin (suc n) → Point
adjoin p F.zero = p
adjoin p (F.suc i) = x i

keep : ∀ ts → Fin (suc n) → Fin (suc (size ts))
keep ts F.zero = F.zero
keep ts (F.suc i) = F.suc (original ts i)

faithful : ∀ ts {i j} → keep ts i ≡ keep ts j → i ≡ j
faithful ts {F.zero} {F.zero} _ = refl
faithful ts {F.suc i} {F.suc j} e = cong F.suc (inject ts (suc-injective e))

lift : ∀ ts {i} → i ∈ (inside ∷ A) → keep ts i ∈ (inside ∷ base ts)
lift ts here = here
lift ts (there h) = there (included ts h)

onto : ∀ ts {j} → j ∈ (inside ∷ base ts) →
  ∃ λ i → i ∈ (inside ∷ A) × keep ts i ≡ j
onto ts here = F.zero , here , refl
onto ts (there h) with cover ts h
... | i , a , e = F.suc i , there a , cong F.suc e

module Result {c e} {C : Set c} (_≈_ : C → C → Set e)
  (δ : ∀ {m} → (Fin m → Point) → Subset m → C)
  (push : Transport.Push _≈_ δ)
  (sym : ∀ {a b} → a ≈ b → b ≈ a)
  (trans : ∀ {a b d} → a ≈ b → b ≈ d → a ≈ d) where

  weighted-invariant : ∀ t ts → let us = t ∷ ts in mass us ≡ 1ℚ →
    δ (place us) (base us ∪ ⁅ root us ⁆) ≈ δ (place us) (base us) →
    δ (adjoin (weighted us)) (inside ∷ A) ≈ δ x A
  weighted-invariant t ts unit inv = trans (sym transport)
    (subst (λ B → δ (place us) B ≈ δ x A) (cong (inside ∷_) (∪-identityʳ (base ts)))
      (Prices.compare _≈_ δ push trans us inv))
    where
    us : List Term
    us = t ∷ ts
    loc : ∀ i → place us (keep ts i) ≡ adjoin (weighted us) i
    loc F.zero = output us unit
    loc (F.suc i) = preserve ts i
    transport : δ (place us) (inside ∷ base ts) ≈ δ (adjoin (weighted us)) (inside ∷ A)
    transport = push {x = adjoin (weighted us)} {place us} {inside ∷ A} {inside ∷ base ts}
      (keep ts) (faithful ts) loc (F.zero , here) (lift ts) (onto ts)
