{-# OPTIONS --safe --without-K #-}
-- A one-sided alternative to Eto, Lemma A.13, for Theorem A.11(a).
-- https://hexagonmath.org/pdf/2612.04265v1#page=47
-- Only upper bounds are needed on the two routes. Search the adjacent
-- wire prices directly. No monotonicity of the differences is needed.
module Arithmetic.DegreePrice where

open import Data.Nat.Base using (ℕ; zero; suc; _+_; _<_; s≤s; z≤n)
import Data.Nat.Properties as N
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Product.Base using (Σ; _×_; _,_)
open import Algebra.Bundles using (CommutativeMonoid)

-- At edge i the next value is either higher, or lower, up to slack.
-- The two alternatives may overlap. The returned vertex is internal.
turn : ∀ {a b} (up : ℕ → Set a) (down : ℕ → Set b) →
  (∀ i → down i ⊎ up i) → ∀ i j → up i → down (suc (i + j)) →
  Σ ℕ (λ k → (k < suc (i + j)) × up k × down (suc k))
turn up down test i zero start end rewrite N.+-identityʳ i = i , N.≤-refl , start , end
turn up down test i (suc j) start end rewrite N.+-suc i j with test (suc i)
... | inj₁ stop = i , s≤s (N.≤-trans (N.m≤m+n i j) (N.n≤1+n (i + j))) , start , stop
... | inj₂ rise = turn up down test (suc i) j rise end

module Costs {c e o} (M : CommutativeMonoid c e)
  (let open CommutativeMonoid M)
  (_≤_ : Carrier → Carrier → Set o)
  (ref : ∀ {x y} → x ≈ y → x ≤ y)
  (chain : ∀ {x y z} → x ≤ y → y ≤ z → x ≤ z)
  (mono : ∀ {x y u v} → x ≤ y → u ≤ v → (x ∙ u) ≤ (y ∙ v)) where

  open import Algebra.Properties.CommutativeSemigroup commutativeSemigroup using (medial)

  -- With Q = n+2 modes take W i to be the price of the wire of size
  -- choose Q i, doubled for the two mixed corners. W 0 = W Q = 0.
  -- The movement bounds are exactly the two endpoint comparisons.
  module Choice (p q slack : Carrier) (W : ℕ → Carrier) where
    up down : ℕ → Set _
    up i = (p ∙ W i) ≤ ((q ∙ W (suc i)) ∙ slack)
    down i = (q ∙ W (suc i)) ≤ ((p ∙ W i) ∙ slack)

    choose : (∀ x y → (x ≤ (y ∙ slack)) ⊎ (y ≤ (x ∙ slack))) →
      ∀ n → up 0 → down (suc n) →
      Σ ℕ (λ k → (suc k < suc (suc n)) × up k × down (suc k))
    choose compare n start end with turn up down
      (λ i → compare (q ∙ W (suc i)) (p ∙ W i)) 0 n start end
    ... | k , small , l , r = k , s≤s small , l , r

  -- Both routes pay the same baseline. Exchange p and q for the second
  -- route. For two moving groups p and q are the two row sums.
  route : ∀ p q w adjacent slack cost →
    (q ∙ adjacent) ≤ ((p ∙ w) ∙ slack) →
    cost ≤ ((q ∙ w) ∙ (q ∙ adjacent)) →
    cost ≤ (((p ∙ q) ∙ (w ∙ w)) ∙ slack)
  route p q w adjacent slack cost bound raw =
    chain raw (chain (mono (ref refl) bound)
      (chain (ref (sym (assoc (q ∙ w) (p ∙ w) slack)))
        (mono (ref (trans (comm (q ∙ w) (p ∙ w)) (medial p w q w))) (ref refl))))
