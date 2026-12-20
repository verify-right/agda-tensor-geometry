{-# OPTIONS --safe --without-K #-}
-- A finite convex combination gives a chain of binary segments.
-- Eto, The Integers We Thought We Knew, Corollary A.4(c).
-- https://hexagonmath.org/pdf/2612.04265v1#page=44
open import Arithmetic.ConvexSplit
open import Data.Nat.Base using (ℕ; suc)
open import Data.Fin.Base as F using (Fin)
open import Data.Fin.Subset using (Subset; Nonempty; outside; _∈_)
module Arithmetic.ConvexSites {n : ℕ} (x : Fin n → Point)
  (A : Subset n) (anchor : Nonempty A) where

open import Data.List.Base using (List; []; _∷_)
open import Data.Vec.Base using (_∷_; there)
open import Data.Product.Base using (_×_; Σ; _,_; proj₁; proj₂)
open import Data.Rational.Base using (ℚ; 0ℚ; 1ℚ; _+_; _≤_)
import Data.Rational.Properties as Q
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong; cong₂; trans; sym)

-- The anchor only provides a location for an empty suffix.
Term = Nonempty A × Σ ℚ (λ a → 0ℚ ≤ a)

mass : List Term → ℚ
mass [] = 0ℚ
mass ((_ , a , _) ∷ ts) = a + mass ts

mass⁺ : ∀ ts → 0ℚ ≤ mass ts
mass⁺ [] = Q.≤-refl
mass⁺ ((_ , a , ha) ∷ ts) = sum⁺ ha (mass⁺ ts)

weighted : List Term → Point
weighted [] = 0ℚ , 0ℚ
weighted (((i , _) , a , _) ∷ ts) = add (scale a (x i)) (weighted ts)

private
  ratio : ∀ (t : Term) ts → Split (proj₁ (proj₂ t)) (mass ts)
  ratio (_ , a , ha) ts = split a (mass ts) ha (mass⁺ ts)

centre : List Term → Point
centre [] = x (proj₁ anchor)
centre (t ∷ ts) = Blend.mix (ratio t ts) (x (proj₁ (proj₁ t))) (centre ts)

-- The invariant avoids division by a suffix mass.
moment : ∀ ts → scale (mass ts) (centre ts) ≡ weighted ts
moment [] = cong₂ _,_ (Q.*-zeroˡ (proj₁ (centre []))) (Q.*-zeroˡ (proj₂ (centre [])))
moment (t@((i , _) , a , _) ∷ ts) =
  trans (Blend.moment (ratio t ts) (x i) (centre ts))
    (cong (add (scale a (x i))) (moment ts))

normalized : ∀ ts → mass ts ≡ 1ℚ → centre ts ≡ weighted ts
normalized ts unit = trans (sym (cong₂ _,_ (Q.*-identityˡ (proj₁ (centre ts)))
  (Q.*-identityˡ (proj₂ (centre ts))))) (trans (cong (λ r → scale r (centre ts))
    (sym unit)) (moment ts))

-- Each suffix gets one fresh site. Original sites keep their order and
-- the original mask excludes every auxiliary point.
size : List Term → ℕ
size [] = n
size (_ ∷ ts) = suc (size ts)

base : ∀ ts → Subset (size ts)
base [] = A
base (_ ∷ ts) = outside ∷ base ts

place : ∀ ts → Fin (size ts) → Point
place [] = x
place (t ∷ ts) F.zero = centre (t ∷ ts)
place (_ ∷ ts) (F.suc i) = place ts i

root : ∀ ts → Fin (size ts)
root [] = proj₁ anchor
root (_ ∷ _) = F.zero

location : ∀ ts → place ts (root ts) ≡ centre ts
location [] = refl
location (_ ∷ _) = refl

output : ∀ ts → mass ts ≡ 1ℚ → place ts (root ts) ≡ weighted ts
output ts one = trans (location ts) (normalized ts one)

original : ∀ ts → Fin n → Fin (size ts)
original [] i = i
original (_ ∷ ts) i = F.suc (original ts i)

preserve : ∀ ts i → place ts (original ts i) ≡ x i
preserve [] i = refl
preserve (_ ∷ ts) i = preserve ts i

included : ∀ ts {i} → i ∈ A → original ts i ∈ base ts
included [] h = h
included (_ ∷ ts) h = there (included ts h)

-- Eliminate the chain into any site predicate closed under binary blends.
build : ∀ {p} ts (P : Fin (size ts) → Set p) →
  (∀ i → i ∈ base ts → P i) →
  (∀ i j k {a b} (s : Split a b) →
    place ts j ≡ Blend.mix s (place ts i) (place ts k) → P i → P k → P j) →
  P (root ts)
build [] P leaf join = leaf (proj₁ anchor) (proj₂ anchor)
build (t@((i , h) , a , ha) ∷ ts) P leaf join =
  join (F.suc (original ts i)) F.zero (F.suc (root ts)) (ratio t ts)
    (sym (cong₂ (Blend.mix (ratio t ts)) (preserve ts i) (location ts)))
    (leaf _ (there (included ts h)))
    (build ts (λ k → P (F.suc k)) (λ k e → leaf (F.suc k) (there e))
      (λ p q r → join (F.suc p) (F.suc q) (F.suc r)))
