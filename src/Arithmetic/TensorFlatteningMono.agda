{-# OPTIONS --safe --without-K #-}
-- Flattening rank is monotone under the legwise action, hence under tensor restriction.
--
--   Flat (retarget As bs) (act As T) ≋ (Lhat · Flat bs T) · Rhat      (`flat-act-matrix`)
--   rk (flat_G (act As T)) ≤ rk (flat_G T)                            (`rank-act`)
--
-- The first line is `Arithmetic.TensorFlattening.flat-act` read through the dictionary
-- Fin (size ds) ≃ Index ds; the second is `Arithmetic.RationalRankMono.mono`.
-- T. Eto, *The Integers We Thought We Knew*, v1, Definition 3.2 (law (mono)),
-- https://hexagonmath.org/pdf/2612.04265v1#page=9 : a flattening rank is a preflat.
module Arithmetic.TensorFlatteningMono where

open import Data.Nat.Base using (ℕ; _≤_)
open import Data.Rational.Base using (ℚ)
open import Relation.Binary.PropositionalEquality using (_≡_; trans; sym)
open import Tensor.Index using (Shape; Index)
open import Arithmetic.TensorFlattening
open import Arithmetic.RationalRank using (Rank)
open import Arithmetic.RationalRankMono using (mono; rank-cong)
open import Arithmetic.RationalRankCompute using (rank-value; rank-certificate)
import Data.Rational.Properties as Q
open import Algebra.Bundles using (CommutativeRing)
open import Tensor.Finite (CommutativeRing.commutativeSemiring Q.+-*-commutativeRing)
  using (Tensor; Maps; act; _·_; _≋_)
open import Matrix.Base (CommutativeRing.semiring Q.+-*-commutativeRing)
  using (≋-sym)

flat-act-matrix : ∀ {es ds} (As : Maps es ds) (bs : Sel ds) (T : Tensor ds) →
  Flat (retarget As bs) (act As T) ≋ ((Lhat As bs · Flat bs T) · Rhat As bs)
flat-act-matrix {es} {ds} As bs T i j = trans
  (flat-act As bs T (enum (inS es (retarget As bs)) i) (enum (outS es (retarget As bs)) j))
  (sym (triple {inS es (retarget As bs)} {inS ds bs} {outS ds bs} {outS es (retarget As bs)}
    (Lm As bs) (flatI bs T) (λ c′ c → Rm As bs c c′) i j))

-- rk (flat_G (act As T)) ≤ rk (flat_G T).
rank-act : ∀ {es ds} (As : Maps es ds) (bs : Sel ds) (T : Tensor ds) →
  rank-value (Flat (retarget As bs) (act As T)) ≤ rank-value (Flat bs T)
rank-act As bs T = mono (Lhat As bs) (Flat bs T) (Rhat As bs) (rank-certificate (Flat bs T))
  (rank-cong (flat-act-matrix As bs T) (rank-certificate (Flat (retarget As bs) (act As T))))
