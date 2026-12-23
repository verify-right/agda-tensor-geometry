{-# OPTIONS --safe --without-K #-}
-- The 4-cycle 0-1-2-3-0 on Fin 4.
module Combinatorics.GraphicRankExample where

open import Data.Nat.Base using (ℕ; _≤_; s≤s; z≤n)
open import Data.Fin.Base using (Fin) renaming (zero to fz; suc to fs)
open import Data.List.Base using (List; []; _∷_)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Product.Base using (_×_; _,_; Σ; proj₁)
open import Data.Empty using (⊥)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Combinatorics.GraphicRank 4

v0 v1 v2 v3 : Fin 4
v0 = fz
v1 = fs fz
v2 = fs (fs fz)
v3 = fs (fs (fs fz))

cycle4 : Edges
cycle4 = (v0 , v1) ∷ (v1 , v2) ∷ (v2 , v3) ∷ (v3 , v0) ∷ []

-- The cycle has rank 3: the last edge closes a cycle.
rank-cycle4 : rank cycle4 ≡ 3
rank-cycle4 = refl

-- The edges after the first form a path, which is a forest.
path : Edges
path = (v1 , v2) ∷ (v2 , v3) ∷ (v3 , v0) ∷ []

path-forest : Forest path
path-forest = cons v1 v2 (cons v2 v3 (cons v3 v0 nil (λ ())) (λ ())) (λ ())

-- The whole cycle is not a forest: its last edge joins vertices already connected.
cycle-not-forest : Forest cycle4 → ⊥
cycle-not-forest (cons _ _ _ ne) = ne refl

-- Augmentation: F₁ = [(0,1)] is extended by an edge of the longer forest `path`.
F₁ : Edges
F₁ = (v0 , v1) ∷ []

F₁-forest : Forest F₁
F₁-forest = cons v0 v1 nil (λ ())

aug : Σ (Fin 4 × Fin 4) λ e → e ∈ path × Forest (e ∷ F₁)
aug = augment F₁-forest path-forest (s≤s (s≤s z≤n))

-- The augmenting edge found is (1,2).
aug-edge : proj₁ aug ≡ (v1 , v2)
aug-edge = refl

rank-mono-example : rank F₁ ≤ rank cycle4
rank-mono-example = rank-mono {F₁} {cycle4} (λ { (here refl) → here refl ; (there ()) })
