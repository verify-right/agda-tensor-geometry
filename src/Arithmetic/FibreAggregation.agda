{-# OPTIONS --safe --without-K #-}
-- Coefficient aggregation over the fibres of a key map.
-- A finite list of weighted items (weight f v, key k v) has total weight
--   Σ_v f v  =  Σ_{x ∈ ks} (Σ_{v : k v = x} f v)
-- for every duplicate-free key list ks that contains all keys.  For the count vectors of an
-- n-th power, with weight the multinomial coefficient and key the exponent sum, the inner
-- sums are the coefficients of the monomials of the power.
module Arithmetic.FibreAggregation where

open import Data.Nat.Base
open import Data.Nat.Properties
open import Data.Nat.ListAction using (sum)
open import Data.Nat.Tactic.RingSolver using (solve-∀)
open import Data.Bool.Base using (if_then_else_)
open import Data.List.Base using (List; []; _∷_; map)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.List.Relation.Unary.All as All using (All; []; _∷_)
open import Data.List.Relation.Unary.All.Properties using (map⁺)
open import Data.List.Relation.Unary.AllPairs using (_∷_)
open import Data.List.Relation.Unary.Unique.Propositional using (Unique)
open import Relation.Nullary.Decidable using (Dec; yes; no)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong; cong₂; sym; trans; _≢_)

-- w if a = x, else 0
pick : ℕ → ℕ → ℕ → ℕ
pick a x w = choose (a ≟ x) w
  where
  choose : Dec (a ≡ x) → ℕ → ℕ
  choose (yes _) w = w
  choose (no _) w = 0

pick-eq : ∀ {a x} w → a ≡ x → pick a x w ≡ w
pick-eq {a} {x} w e with a ≟ x
... | yes _ = refl
... | no ne = ⊥-elim′ (ne e)
  where open import Data.Empty renaming (⊥-elim to ⊥-elim′)

pick-ne : ∀ {a x} w → a ≢ x → pick a x w ≡ 0
pick-ne {a} {x} w ne with a ≟ x
... | yes e = ⊥-elim′ (ne e)
  where open import Data.Empty renaming (⊥-elim to ⊥-elim′)
... | no _ = refl

-- Σ_{x∈ks} pick a x w = w when a occurs in the duplicate-free list ks.
spread : ∀ {a ks} w → Unique ks → a ∈ ks → sum (map (λ x → pick a x w) ks) ≡ w
spread {a} w (px ∷ u) (here {x} {ys} e) =
  trans (cong₂ _+_ (pick-eq w e) (zeros (All.map (λ ne → λ q → ne (trans (sym e) q)) px)))
        (+-identityʳ w)
  where
  zeros : ∀ {ys} → All (λ y → a ≢ y) ys → sum (map (λ y → pick a y w) ys) ≡ 0
  zeros [] = refl
  zeros {y ∷ ys} (h All.∷ hs) = trans (cong₂ _+_ (pick-ne w h) (zeros hs)) refl
spread {a} w (px ∷ u) (there {x} m) =
  trans (cong₂ _+_ (pick-ne w (λ q → All.lookup px m (sym q))) (spread w u m)) refl

sum-map-+ : ∀ {A : Set} (g h : A → ℕ) xs →
  sum (map (λ x → g x + h x) xs) ≡ sum (map g xs) + sum (map h xs)
sum-map-+ g h [] = refl
sum-map-+ g h (x ∷ xs) = trans (cong (g x + h x +_) (sum-map-+ g h xs))
  (inter (g x) (h x) _ _)
  where
  inter : ∀ a b c d → a + b + (c + d) ≡ (a + c) + (b + d)
  inter = solve-∀

sum-zero : ∀ {A : Set} (xs : List A) → sum (map (λ _ → 0) xs) ≡ 0
sum-zero [] = refl
sum-zero (x ∷ xs) = sum-zero xs

module _ {A : Set} (f : A → ℕ) (k : A → ℕ) where

  -- the aggregated coefficient over the key x
  fibre : ℕ → List A → ℕ
  fibre x vs = sum (map (λ v → pick (k v) x (f v)) vs)

  -- every key is counted once: summing the fibres gives the total weight
  aggregate : ∀ {ks} → Unique ks → ∀ vs → All (λ v → k v ∈ ks) vs →
    sum (map (λ x → fibre x vs) ks) ≡ sum (map f vs)
  aggregate {ks} u [] [] = sum-zero ks
  aggregate {ks} u (v ∷ vs) (m ∷ ms) =
    trans (sum-map-+ (λ x → pick (k v) x (f v)) (λ x → fibre x vs) ks)
          (cong₂ _+_ (spread (f v) u m) (aggregate u vs ms))
