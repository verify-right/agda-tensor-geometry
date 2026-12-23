{-# OPTIONS --safe --without-K #-}
-- The sphere x² + y² = 25 in ℕ² has 4 points; none is the midpoint of two others.
-- Without the equal-norm hypothesis the theorem fails: (0,0), (1,1), (2,2).
module Combinatorics.SphereAPFreeExample where

open import Data.Nat.Base using (ℕ; _+_; _*_)
open import Data.Nat.Properties using (_≟_)
open import Data.Bool.Base using (Bool; true; false; _∧_; not; _∨_)
open import Data.List.Base using (List; _∷_; []; all; any; filter)
open import Data.Product.Base using (_×_; _,_)
open import Data.Fin.Base using (Fin; zero; suc)
open import Relation.Nullary.Decidable using (does)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Combinatorics.SphereAPFree

P : Set
P = ℕ × ℕ

sphere25 : List P
sphere25 = (0 , 5) ∷ (3 , 4) ∷ (4 , 3) ∷ (5 , 0) ∷ []

eqP : P → P → Bool
eqP (a , b) (c , d) = does (a ≟ c) ∧ does (b ≟ d)

-- x + z = 2y with x ≠ z, y on the sphere: never.
midpoint : P → P → P → Bool
midpoint (a , b) (c , d) (e , f) = does (a + c ≟ 2 * e) ∧ does (b + d ≟ 2 * f)

apFreeCheck : Bool
apFreeCheck = all (λ x → all (λ z → all (λ y → not (midpoint x z y) ∨ eqP x z) sphere25) sphere25) sphere25

apFree : apFreeCheck ≡ true
apFree = refl

-- Failure without equal norms: norms 0, 2, 8.
v : ℕ → Fin 2 → ℕ
v k _ = k

fails : (∀ i → v 0 i + v 2 i ≡ 2 * v 1 i) × (norm² 2 (v 0) ≡ 0) × (norm² 2 (v 1) ≡ 2) × (norm² 2 (v 2) ≡ 8)
fails = (λ { zero → refl ; (suc zero) → refl }) , refl , refl , refl
