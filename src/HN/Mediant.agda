{-# OPTIONS --safe --without-K #-}
-- Rank–degree slopes satisfy the seesaw (mediant property), in cross-multiplied integer form.
--
-- For x < y < z with rank steps ρ₁ = R y − R x > 0, ρ₂ = R z − R y > 0 and degree steps δ₁, δ₂ (the degree
-- is additive on the chain), the slopes are  l = δ₁/ρ₁,  r = δ₂/ρ₂,  t = (δ₁+δ₂)/(ρ₁+ρ₂).
-- With cross = δ₂ρ₁ − δ₁ρ₂ (the sign of r − l):
--     (δ₁+δ₂)·ρ₁ − δ₁·(ρ₁+ρ₂) = cross   so  t − l has the sign of cross   (`total-minus-left`),
--     δ₂·(ρ₁+ρ₂) − (δ₁+δ₂)·ρ₂ = cross   so  r − t has the sign of cross   (`right-minus-total`).
-- Hence l, t, r are strictly increasing (cross > 0), strictly decreasing (cross < 0) or equal (cross = 0): the seesaw of
-- `HN.Seesaw`, with no division. Source: Chen & Jeannin, *Harder–Narasimhan Games*, `PayoffFunction/Slope.lean`
-- (`slope`, `IsSlopeLike`).
module HN.Mediant where

open import Data.Integer.Base using (ℤ; _+_; _-_; _*_)
open import Data.Integer.Tactic.RingSolver using (solve-∀)
open import Relation.Binary.PropositionalEquality using (_≡_)


total-minus-left : ∀ δ₁ δ₂ ρ₁ ρ₂ → (δ₁ + δ₂) * ρ₁ - δ₁ * (ρ₁ + ρ₂) ≡ δ₂ * ρ₁ - δ₁ * ρ₂
total-minus-left = solve-∀

right-minus-total : ∀ δ₁ δ₂ ρ₁ ρ₂ → δ₂ * (ρ₁ + ρ₂) - (δ₁ + δ₂) * ρ₂ ≡ δ₂ * ρ₁ - δ₁ * ρ₂
right-minus-total = solve-∀
