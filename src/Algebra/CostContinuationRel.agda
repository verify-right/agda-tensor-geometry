{-# OPTIONS --safe --without-K #-}
-- The continuation cost predicate is a cost relation.
--
-- Fix a commutative monoid M, a cost relation C on M and an answer type A.
-- Write J X = (X → A) → A for the continuation monad of Algebra.CostContinuation
-- (Moggi, Notions of computation and monads, Information and Computation
-- 93 (1991), 55–92, https://doi.org/10.1016/0890-5401(91)90052-4). Each of
-- Algebra.CostContinuationUp, Algebra.CostContinuationAdd,
-- Algebra.CostContinuationRoot and Algebra.CostContinuationUnit defines
--   H x r = ∀ δ > 0. J (C x (r + δ)).
-- Those modules prove that H respects monoid equality, is upward closed,
-- contains the monoid unit at cost 0, adds under the monoid product, and
-- obeys the root law. The root law is Strassen's price root rule, The
-- asymptotic spectrum of tensors, J. reine angew. Math. 384 (1988), 102–152,
-- https://eudml.org/doc/153001, as proved for H in Algebra.CostContinuationRoot.
-- This module only assembles those five lemmas as one CostRelation, of level
-- p ⊔ ℓa. An element of C x r is an element of H x r by
-- CostContinuationUp.C⇒H. No excluded middle or function extensionality is
-- used. This is not a pin, a lower bound or a bisection.
open import Algebra.Bundles using (CommutativeMonoid)
open import Algebra.CostSaturation using (CostRelation)
open import Level using (_⊔_)

module Algebra.CostContinuationRel {c ℓ p ℓa}
  (M : CommutativeMonoid c ℓ)
  (R : CostRelation M p)
  (A : Set ℓa)
  where

open import Algebra.CostContinuationUp M R A using (H; C⇒H) public
open import Algebra.CostContinuationUp M R A using (H-up)
open import Algebra.CostContinuationAdd M R A using (H-add)
open import Algebra.CostContinuationRoot M R A using (H-root)
open import Algebra.CostContinuationUnit M R A using (H-cong; H-unit)

-- H, with the five continuation laws, is a cost relation on M.
continuation : CostRelation M (p ⊔ ℓa)
continuation = record
  { C = H
  ; cong = λ {x} {y} {r} → H-cong {x} {y} {r}
  ; up = λ {x} {r} {s} → H-up {x} {r} {s}
  ; unit = H-unit
  ; add = λ {x} {y} {r} {s} → H-add {x} {y} {r} {s}
  ; root = λ {x} {r} → H-root {x} {r}
  }
