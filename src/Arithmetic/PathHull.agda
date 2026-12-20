{-# OPTIONS --safe --without-K #-}
-- Eto, The Integers We Thought We Knew, Corollary A.4(b,c).
-- https://hexagonmath.org/pdf/2612.04265v1#page=44
-- A finite universe can include auxiliary points used in segment proofs.
open import Data.Nat.Base using (ℕ)
module Arithmetic.PathHull {n : ℕ} where

open import Arithmetic.Intersecting {n} using (extend; merge; module Prices)
open import Algebra.Bundles using (CommutativeMonoid)
open import Data.Fin.Base using (Fin)
open import Data.Fin.Subset
open import Data.Fin.Subset.Properties
open import Data.List.Base using (List; []; _∷_)
open import Data.Product.Base using (_,_; _×_)
open import Relation.Binary.PropositionalEquality using (subst) renaming (sym to ≡-sym)

private
  Site = Fin n
  Mask = Subset n

pair : Site → Site → Mask
pair p q = ⁅ p ⁆ ∪ ⁅ q ⁆

private
  sing : ∀ {p : Site} {A} → p ∈ A → ⁅ p ⁆ ⊆ A
  sing {p} {A} h e = subst (_∈ A) (≡-sym (x∈⁅y⁆⇒x≡y p e)) h

  left : ∀ p q → p ∈ pair p q
  left p q = p⊆p∪q ⁅ q ⁆ (x∈⁅x⁆ p)

  right : ∀ p q → q ∈ pair p q
  right p q = q⊆p∪q ⁅ p ⁆ ⁅ q ⁆ (x∈⁅x⁆ q)

vertices : Site → List Site → Mask
vertices p [] = ⁅ p ⁆
vertices p (q ∷ xs) = pair p q ∪ vertices q xs

start : ∀ p xs → p ∈ vertices p xs
start p [] = x∈⁅x⁆ p
start p (q ∷ xs) = p⊆p∪q (vertices q xs) (left p q)

module Geometry {c e o} (M : CommutativeMonoid c e)
  (let open CommutativeMonoid M)
  (_≤_ : Carrier → Carrier → Set o)
  (ref : ∀ {x y} → x ≈ y → x ≤ y)
  (chain : ∀ {x y z} → x ≤ y → y ≤ z → x ≤ z)
  (mono : ∀ {x y u v} → x ≤ y → u ≤ v → (x ∙ u) ≤ (y ∙ v))
  (δ : Mask → Carrier)
  (sub : Prices.Intersecting M _≤_ ref chain mono δ)
  (point : ∀ p → δ ⁅ p ⁆ ≈ ε)
  (grows : ∀ {A B} → Nonempty A → A ⊆ B → δ A ≤ δ B) where

  -- Pair prices give the distance. In Eto this is A.1(d).
  d : Site → Site → Carrier
  d p q = δ (pair p q)

  length : Site → List Site → Carrier
  length p [] = ε
  length p (q ∷ xs) = d p q ∙ length q xs

  private
    id≤ : ∀ {x} → x ≤ x
    id≤ = ref refl

  pair-bound : ∀ {p q A} → p ∈ A → q ∈ A → d p q ≤ δ A
  pair-bound {p} {q} h k = grows (p , left p q) (merge (sing h) (sing k))

  join-bound : ∀ A B → Nonempty (A ∩ B) → δ (A ∪ B) ≤ (δ A ∙ δ B)
  join-bound A B (p , h) = chain (ref (sym (identityʳ (δ (A ∪ B)))))
    (chain (mono id≤ (chain (ref (sym (point p)))
      (grows (p , x∈⁅x⁆ p) (sing h)))) (sub A B (p , h)))

  -- Repeated sites are allowed. Each edge meets the suffix at q.
  path : ∀ p xs → δ (vertices p xs) ≤ length p xs
  path p [] = ref (point p)
  path p (q ∷ xs) = chain (join-bound (pair p q) (vertices q xs)
    (q , x∈p∩q⁺ (right p q , start q xs))) (mono id≤ (path q xs))
