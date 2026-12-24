{-# OPTIONS --safe --without-K #-}
-- A triple of points with vanishing orientation is collinear: every triple of its members has
-- vanishing orientation (Arithmetic.PlanarHullCollinear.Collinear).
module Arithmetic.TripleCollinear where

open import Arithmetic.Orientation using (orient; orient-cyclic; orient-swap; orient-same₁; orient-same₂; orient-same₃)
open import Arithmetic.PlanarHullCollinear using (Collinear)
open import Arithmetic.ConvexSplit using (Point)
open import Data.List.Base using (_∷_; [])
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Rational.Base using (0ℚ)
import Data.Rational.Base as R
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong)

col3 : ∀ {a b c : Point} → orient a b c ≡ 0ℚ → Collinear (a ∷ b ∷ c ∷ [])
col3 {a} {b} {c} h m₁ m₂ m₃ = go (mem3 m₁) (mem3 m₂) (mem3 m₃)
  where
  mem3 : ∀ {p} → p ∈ a ∷ b ∷ c ∷ [] → p ≡ a ⊎ p ≡ b ⊎ p ≡ c
  mem3 (here e) = inj₁ e
  mem3 (there (here e)) = inj₂ (inj₁ e)
  mem3 (there (there (here e))) = inj₂ (inj₂ e)
  go : ∀ {p q r} → p ≡ a ⊎ p ≡ b ⊎ p ≡ c → q ≡ a ⊎ q ≡ b ⊎ q ≡ c → r ≡ a ⊎ r ≡ b ⊎ r ≡ c → orient p q r ≡ 0ℚ
  go (inj₁ refl) (inj₁ refl) (inj₁ refl) = orient-same₁ a a
  go (inj₁ refl) (inj₁ refl) (inj₂ (inj₁ refl)) = orient-same₁ a b
  go (inj₁ refl) (inj₁ refl) (inj₂ (inj₂ refl)) = orient-same₁ a c
  go (inj₁ refl) (inj₂ (inj₁ refl)) (inj₁ refl) = orient-same₂ a b
  go (inj₁ refl) (inj₂ (inj₁ refl)) (inj₂ (inj₁ refl)) = orient-same₃ a b
  go (inj₁ refl) (inj₂ (inj₁ refl)) (inj₂ (inj₂ refl)) = h
  go (inj₁ refl) (inj₂ (inj₂ refl)) (inj₁ refl) = orient-same₂ a c
  go (inj₁ refl) (inj₂ (inj₂ refl)) (inj₂ (inj₁ refl)) = (trans (orient-cyclic a c b) (trans (orient-swap b c a) (cong R.-_ (trans (sym (orient-cyclic a b c)) h))))
  go (inj₁ refl) (inj₂ (inj₂ refl)) (inj₂ (inj₂ refl)) = orient-same₃ a c
  go (inj₂ (inj₁ refl)) (inj₁ refl) (inj₁ refl) = orient-same₃ b a
  go (inj₂ (inj₁ refl)) (inj₁ refl) (inj₂ (inj₁ refl)) = orient-same₂ b a
  go (inj₂ (inj₁ refl)) (inj₁ refl) (inj₂ (inj₂ refl)) = (trans (orient-swap a b c) (cong R.-_ h))
  go (inj₂ (inj₁ refl)) (inj₂ (inj₁ refl)) (inj₁ refl) = orient-same₁ b a
  go (inj₂ (inj₁ refl)) (inj₂ (inj₁ refl)) (inj₂ (inj₁ refl)) = orient-same₁ b b
  go (inj₂ (inj₁ refl)) (inj₂ (inj₁ refl)) (inj₂ (inj₂ refl)) = orient-same₁ b c
  go (inj₂ (inj₁ refl)) (inj₂ (inj₂ refl)) (inj₁ refl) = (trans (sym (orient-cyclic a b c)) h)
  go (inj₂ (inj₁ refl)) (inj₂ (inj₂ refl)) (inj₂ (inj₁ refl)) = orient-same₂ b c
  go (inj₂ (inj₁ refl)) (inj₂ (inj₂ refl)) (inj₂ (inj₂ refl)) = orient-same₃ b c
  go (inj₂ (inj₂ refl)) (inj₁ refl) (inj₁ refl) = orient-same₃ c a
  go (inj₂ (inj₂ refl)) (inj₁ refl) (inj₂ (inj₁ refl)) = (trans (sym (orient-cyclic b c a)) (trans (sym (orient-cyclic a b c)) h))
  go (inj₂ (inj₂ refl)) (inj₁ refl) (inj₂ (inj₂ refl)) = orient-same₂ c a
  go (inj₂ (inj₂ refl)) (inj₂ (inj₁ refl)) (inj₁ refl) = (trans (orient-swap b c a) (cong R.-_ (trans (sym (orient-cyclic a b c)) h)))
  go (inj₂ (inj₂ refl)) (inj₂ (inj₁ refl)) (inj₂ (inj₁ refl)) = orient-same₃ c b
  go (inj₂ (inj₂ refl)) (inj₂ (inj₁ refl)) (inj₂ (inj₂ refl)) = orient-same₂ c b
  go (inj₂ (inj₂ refl)) (inj₂ (inj₂ refl)) (inj₁ refl) = orient-same₁ c a
  go (inj₂ (inj₂ refl)) (inj₂ (inj₂ refl)) (inj₂ (inj₁ refl)) = orient-same₁ c b
  go (inj₂ (inj₂ refl)) (inj₂ (inj₂ refl)) (inj₂ (inj₂ refl)) = orient-same₁ c c

