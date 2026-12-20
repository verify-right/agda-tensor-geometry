{-# OPTIONS --safe --without-K #-}
-- Constructive order argument for Eto, The Integers We Thought We Knew,
-- Lemma A.2(b). https://hexagonmath.org/pdf/2612.04265v1#page=43
open import Algebra.Bundles using (CommutativeMonoid)
module Arithmetic.LinearOverhead {c e o} (commutativeMonoid : CommutativeMonoid c e)
  (let open CommutativeMonoid commutativeMonoid)
  (_≤_ : Carrier → Carrier → Set o)
  (≤-reflexive : ∀ {x y} → x ≈ y → x ≤ y)
  (≤-trans : ∀ {x y z} → x ≤ y → y ≤ z → x ≤ z)
  (∙-mono : ∀ {x y u v} → x ≤ y → u ≤ v → (x ∙ u) ≤ (y ∙ v)) where

open import Algebra.Properties.CommutativeMonoid.Mult commutativeMonoid
  using (_×_; ×-assocˡ; ×-distrib-+; ×-homo-1)
open import Data.Nat.Base as N using (ℕ; zero; suc; _*_; _+_)
import Data.Nat.Properties as P

-- Archimedean comparison with a fixed additive error. Only positive
-- repetitions are tested. No division or decidability of order is used.
Archimedean : Set _
Archimedean = ∀ a b d → (∀ i → (suc i × a) ≤ ((suc i × b) ∙ d)) → a ≤ b

-- L n charges for n+1 labels. Grouping a label into a pair costs at
-- most the sum of the two prices. This also covers a singleton factor.
Grouping : (ℕ → Carrier) → Set _
Grouping L = ∀ {n} a b → suc n N.≤ suc a * suc b → L n ≤ (L a ∙ L b)

private
  id≤ : ∀ {x} → x ≤ x
  id≤ = ≤-reflexive refl

  pair : ∀ m n → suc (m * n) N.≤ suc m * suc n
  pair m n rewrite P.*-suc m n =
    N.s≤s (P.≤-trans (P.m≤n+m (m * n) m) (P.m≤n+m (m + m * n) n))

  grow : ∀ m → suc (suc m) N.≤ 2 * suc m
  grow m = N.s≤s (P.≤-trans (P.≤-reflexive (P.+-comm 1 m))
    (P.+-monoʳ-≤ m (N.s≤s N.z≤n)))

module Cost (L : ℕ → Carrier) (group : Grouping L) where
  linear : ∀ i → L (suc i) ≤ (suc i × L 1)
  linear zero = ≤-reflexive (sym (×-homo-1 (L 1)))
  linear (suc i) = ≤-trans (group 1 (suc i) (grow (suc i)))
    (∙-mono id≤ (linear i))

  -- Freeze r and vary m in the power mr. The error L(mrD) is at most
  -- m copies of L(1) plus a constant depending on r. Removing the latter
  -- leaves a single copy of L(1), independent of r.
  eliminate : Archimedean → ∀ D a b →
    (∀ k → (k × a) ≤ ((k × b) ∙ L (k * D))) → a ≤ b
  eliminate arch D a b bound = arch a b (L 1) outer
    where
    outer : ∀ j → (suc j × a) ≤ ((suc j × b) ∙ L 1)
    outer j = arch (r × a) ((r × b) ∙ L 1) (L (r * D)) inner
      where
      r = suc j
      inner : ∀ i → (suc i × (r × a)) ≤ ((suc i × ((r × b) ∙ L 1)) ∙ L (r * D))
      inner i = ≤-trans (≤-reflexive (×-assocˡ a m r))
        (≤-trans (bound (m * r))
        (≤-trans (∙-mono (≤-reflexive (sym (×-assocˡ b m r))) cost)
        (≤-trans (≤-reflexive (sym (assoc (m × (r × b)) (m × L 1) (L (r * D)))))
          (∙-mono (≤-reflexive (sym (×-distrib-+ (r × b) (L 1) m))) id≤))))
        where
        m = suc i
        cost : L ((m * r) * D) ≤ ((m × L 1) ∙ L (r * D))
        cost rewrite P.*-assoc m r D = ≤-trans (group m (r * D) (pair m (r * D)))
          (∙-mono (linear i) id≤)
