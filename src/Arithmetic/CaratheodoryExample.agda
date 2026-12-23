{-# OPTIONS --safe --without-K #-}
-- Examples for Arithmetic.Caratheodory (types only: no rational evaluation).
module Arithmetic.CaratheodoryExample where

open import Arithmetic.AffineDependence
open import Arithmetic.Caratheodory
open import Arithmetic.ConvexSplit using (Point)
open import Arithmetic.PlanarHull using (InHull)
open import Data.List.Base using (List; _∷_; []; length)
open import Data.Nat.Base using (_≤_)
open import Data.Product.Base using (Σ; _×_; _,_)

-- Any five points: a hull point of five generators needs at most three.
five : ∀ (a b c d e x : Point) → InHull (a ∷ b ∷ c ∷ d ∷ e ∷ []) x →
  Σ (List Point) λ B → length B ≤ 3 × InHull B x
five a b c d e x h with caratheodory-sub (a ∷ b ∷ c ∷ d ∷ e ∷ []) x h
... | B , _ , l , hb = B , l , hb
