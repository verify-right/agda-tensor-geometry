{-# OPTIONS --safe --without-K #-}
-- Eto, The Integers We Thought We Knew, Theorem A.11(b,c).
-- https://hexagonmath.org/pdf/2612.04265v1#page=48
-- Compare increments without subtracting prices. On a rational grid
-- this gives the full chord inequality without a continuity hypothesis.
open import Algebra.Bundles using (CommutativeMonoid)
module Arithmetic.DiscreteChord {c e o} (M : CommutativeMonoid c e)
  (let open CommutativeMonoid M)
  (_≤_ : Carrier → Carrier → Set o)
  (ref : ∀ {x y} → x ≈ y → x ≤ y)
  (chain : ∀ {x y z} → x ≤ y → y ≤ z → x ≤ z)
  (mono : ∀ {x y u v} → x ≤ y → u ≤ v → (x ∙ u) ≤ (y ∙ v))
  (cancel : ∀ x y d → (x ∙ d) ≤ (y ∙ d) → x ≤ y) where

open import Data.Nat.Base as N using (ℕ; zero; suc; _+_; s≤s; z≤n)
import Data.Nat.Properties as P
import Data.Sum.Base
open import Data.Product.Base using (Σ; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; cong) renaming (sym to ≡-sym)
open import Algebra.Properties.CommutativeMonoid.Mult M using (_×_; ×-homo-+)
open import Algebra.Properties.CommutativeSemigroup commutativeSemigroup
  using (xy∙z≈xz∙y; xy∙z≈y∙xz; x∙yz≈y∙xz)
open import Arithmetic.LinearOverhead M _≤_ ref chain mono using (Archimedean)

-- The increment from a to b is at most that from c to d.
Slope : Carrier → Carrier → Carrier → Carrier → Set _
Slope a b c d = (b ∙ c) ≤ (a ∙ d)

private
  id≤ : ∀ {x} → x ≤ x
  id≤ = ref refl

  successive : ∀ a b c d e f → Slope a b c d → Slope c d e f → Slope a b e f
  successive a b c d e f h g = cancel (b ∙ e) (a ∙ f) c
    (chain (ref (xy∙z≈xz∙y b e c))
    (chain (mono h id≤)
    (chain (ref (assoc a d e))
    (chain (mono id≤ g) (ref (trans (sym (assoc a c f)) (xy∙z≈xz∙y a c f)))))))

  add-right : ∀ a b c d e f g → Slope a b c d → Slope e f d g →
    Slope (a ∙ e) (b ∙ f) c g
  add-right a b c d e f g h p = chain (ref (xy∙z≈y∙xz b f c))
    (chain (mono id≤ h) (chain (ref (x∙yz≈y∙xz f a d))
      (chain (mono id≤ p) (ref (sym (assoc a e g))))))

  reverse : ∀ a b c d → Slope a b c d → Slope d c b a
  reverse a b c d h = chain (ref (comm c b)) (chain h (ref (comm a d)))

  add-left : ∀ a b c d e f g → Slope b c d e → Slope a b f g →
    Slope a c (d ∙ f) (e ∙ g)
  add-left a b c d e f g h p = reverse (e ∙ g) (d ∙ f) c a
    (add-right e d c b g f a (reverse b c d e h) (reverse a b f g p))

module Grid (f : ℕ → Carrier) where
  Midpoints : ℕ → Set _
  Midpoints n = ∀ i → suc (suc i) N.≤ n →
    Slope (f i) (f (suc i)) (f (suc i)) (f (suc (suc i)))

  private
    module Steps (n : ℕ) (mid : Midpoints n) where
      edge : ∀ i j → i N.≤ j → suc j N.≤ n →
        Slope (f i) (f (suc i)) (f j) (f (suc j))
      edge i j le end with P.m≤n⇒m<n∨m≡n le
      ... | Data.Sum.Base.inj₂ eq rewrite eq = ref (comm (f (suc j)) (f j))
      edge i (suc j) le end | Data.Sum.Base.inj₁ (s≤s lt) =
        successive (f i) (f (suc i)) (f j) (f (suc j)) (f (suc j)) (f (suc (suc j)))
          (edge i j lt (P.≤-trans (P.n≤1+n (suc j)) end)) (mid j end)

      -- Sum the comparison with each edge of the right interval.
      right : ∀ i k j → i N.≤ k → j + k N.≤ n →
        Slope (j × f i) (j × f (suc i)) (f k) (f (j + k))
      right i k zero le end = id≤
      right i k (suc j) le end =
        commute (add-right (j × f i) (j × f (suc i)) (f k) (f (j + k))
          (f i) (f (suc i)) (f (suc j + k))
          (right i k j le (P.≤-trans (P.n≤1+n (j + k)) end))
          (edge i (j + k) (P.≤-trans le (P.m≤n+m k j)) end)
          )
        where
        commute : Slope ((j × f i) ∙ f i) ((j × f (suc i)) ∙ f (suc i)) (f k) (f (suc j + k)) →
          Slope (suc j × f i) (suc j × f (suc i)) (f k) (f (suc j + k))
        commute h = chain (mono (ref (comm (f (suc i)) (j × f (suc i)))) id≤)
          (chain h (mono (ref (comm (j × f i) (f i))) id≤))

      -- Sum over the left interval, keeping its right endpoint k fixed.
      rectangle : ∀ i k j → i N.≤ k → j + k N.≤ n →
        Slope (j × f 0) (j × f i) (i × f k) (i × f (j + k))
      rectangle zero k j le end = id≤
      rectangle (suc i) k j le end =
        add-left (j × f 0) (j × f i) (j × f (suc i))
          (f k) (f (j + k)) (i × f k) (i × f (j + k))
          (right i k j (P.≤-trans (P.n≤1+n i) le) end)
          (rectangle i k j (P.≤-trans (P.n≤1+n i) le) end)

  chord : ∀ k j → Midpoints (j + k) →
    ((j + k) × f k) ≤ ((j × f 0) ∙ (k × f (j + k)))
  chord k j mid = chain (ref (×-homo-+ (f k) j k))
    (Steps.rectangle (j + k) mid k k j P.≤-refl P.≤-refl)

  bounded-ray : Archimedean → ε ≤ f 0 → ∀ K → (∀ i → f i ≤ K) →
    (∀ n → Midpoints n) → f 1 ≤ f 0
  bounded-ray arch pos K bound mid = arch (f 1) (f 0) K step
    where
    step : ∀ i → (suc i × f 1) ≤ ((suc i × f 0) ∙ K)
    step i = chain (ref (sym (identityʳ (suc i × f 1))))
      (chain (mono id≤ pos)
        (chain (Steps.right n (mid n) 0 0 (suc i) z≤n P.≤-refl) (mono id≤ (bound n))))
      where n = suc i + 0

-- A translation and its inverse act on placements. The upper bound
-- may depend on the starting placement, but must cover its entire ray.
module Translation {a} {X : Set a} (price : X → Carrier)
  (arch : Archimedean) (positive : ∀ x → ε ≤ price x) where

  orbit : (X → X) → X → ℕ → X
  orbit t x zero = x
  orbit t x (suc i) = t (orbit t x i)

  Convex : (X → X) → Set _
  Convex t = ∀ x → (price (t x) ∙ price (t x)) ≤ (price x ∙ price (t (t x)))

  Bounded : (X → X) → Set _
  Bounded t = ∀ x → Σ Carrier (λ K → ∀ i → price (orbit t x i) ≤ K)

  decrease : ∀ t → Convex t → Bounded t → ∀ x → price (t x) ≤ price x
  decrease t mid bd x = Grid.bounded-ray (λ i → price (orbit t x i))
    arch (positive x) (proj₁ (bd x)) (proj₂ (bd x)) (λ n i _ → mid (orbit t x i))

  invariant : ∀ t u → (∀ x → u (t x) ≡ x) → Convex t → Bounded t → Bounded u →
    (∀ {x y} → x ≤ y → y ≤ x → x ≈ y) → (∀ x → t (u x) ≡ x) →
    ∀ x → price (t x) ≈ price x
  invariant t u back mid up down anti forth x = anti (decrease t mid up x) other
    where
    reverse-mid : Convex u
    reverse-mid y = chain (ref (∙-cong (at (u y)) (at (u y))))
      (chain (mid (u (u y))) (ref (trans (∙-cong refl (twice-at y)) (comm (price (u (u y))) (price y)))))
      where
      at : ∀ z → price z ≈ price (t (u z))
      at z = reflexive (cong price (≡-sym (forth z)))
      twice-at : ∀ z → price (t (t (u (u z)))) ≈ price z
      twice-at z rewrite forth (u z) | forth z = refl
    other : price x ≤ price (t x)
    other = chain (ref (reflexive (cong price (≡-sym (back x))))) (decrease u reverse-mid down (t x))
