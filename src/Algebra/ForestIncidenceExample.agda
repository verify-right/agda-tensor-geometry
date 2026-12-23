{-# OPTIONS --safe --without-K #-}
-- Reduced incidence matrices of the path and the star on 4 vertices, over ℤ.
module Algebra.ForestIncidenceExample where

open import Data.Fin.Base using (zero; suc)
open import Data.Integer.Base using (ℤ; +_; -_)
open import Data.Integer.Properties using (+-*-commutativeRing)
open import Data.Maybe.Base using (nothing; just)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Algebra.ForestIncidence +-*-commutativeRing
open import Algebra.Bundles using (CommutativeRing)
open import Matrix.Base (CommutativeRing.semiring +-*-commutativeRing) using (_·_)

-- Path r — v₁ — v₂ — v₃ rooted at r: each new vertex hangs off the previous one.
path : Forest 3
path = leaf (leaf (leaf empty nothing) (just zero)) (just zero)

-- Star with centre v₁ (non-root) and leaves v₂, v₃; root r adjacent to v₁.
star : Forest 3
star = leaf (leaf (leaf empty nothing) (just zero)) (just (suc zero))

-- Integral inverse entries.
path-inv : inv path (suc (suc zero)) zero ≡ + 1
path-inv = refl

-- A · L = I at an off-diagonal and a diagonal entry (all entries: `inc·inv`).
path-off : (inc path · inv path) (suc zero) (suc (suc zero)) ≡ + 0
path-off = refl

star-diag : (inc star · inv star) (suc zero) (suc zero) ≡ + 1
star-diag = refl

