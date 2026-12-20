{-# OPTIONS --safe --without-K #-}
-- The degree ℓ chosen by DegreeBracket.degree-bracket is interior:
-- 0 < ℓ < Q. This is exactly the hypothesis FermionSplitWitness.nonzero
-- needs (with n = Q, k = ℓ) to build nonvanishing fermionic witnesses at
-- that same ℓ, and DegreeBracket.binomial-bracket is available for the
-- same Bracket record, so one bracket serves both purposes at once.
--
-- Source: Tokuhiro Eto, "The Integers We Thought We Knew", v1, Lemma
-- A.13 (choice of the degree, 1 ≤ ℓ ≤ Q − 1), hexagon:2612.04265v1,
-- https://hexagonmath.org/pdf/2612.04265v1#page=47 — see
-- Arithmetic.DegreeBracket for the bracketing statement and proof.
open import Algebra.Bundles using (CommutativeRing)
module Arithmetic.DegreeInterior {c ℓr} (R : CommutativeRing c ℓr) where

open import Data.Nat.Base using (ℕ; suc; zero; _<_; _≤_; _+_; z≤n; s≤s)
import Data.Nat.Properties as ℕP
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (Σ; _×_; _,_)
open import Relation.Nullary using (¬_)
open import Relation.Binary.PropositionalEquality using (_≡_; sym; subst)

open import Arithmetic.DegreeBracket using (Bracket; BinomialBracket; binomial-bracket)
open Bracket using (ℓ; k; j; split)
open import Arithmetic.FermionBasis using (Basis)
open import Arithmetic.FermionSplit R using (module Grade)
open import Arithmetic.FermionSplitWitness R using (nonzero)

open CommutativeRing R using (Carrier) renaming (_≈_ to _≈R_; 0# to 0#R)

-- 0 < ℓ holds for any Bracket, since ℓ = suc k.
0<ℓ : ∀ {Q a b} (B : Bracket Q a b) → 0 < ℓ B
0<ℓ B = s≤s z≤n

-- ℓ < Q holds because split exhibits Q as ℓ + suc j.
ℓ<Q : ∀ {Q a b} (B : Bracket Q a b) → ℓ B < Q
ℓ<Q B = subst (ℓ B <_) (split B) (ℕP.m<m+n (ℓ B) {suc (j B)} (s≤s z≤n))

-- The degree ℓ selected by degree-bracket simultaneously satisfies the
-- binomial bracket (R₊/R ≤ a/b ≤ 4R₊/R etc.) and the hypotheses of
-- FermionSplitWitness.nonzero, so both can be instantiated at the same ℓ.
interior-witnesses :
  ∀ {Q a b} (B : Bracket Q a b)
  (u : Fin Q → Carrier) (i : Fin Q) → ¬ (u i ≈R 0#R) →
  BinomialBracket B ×
  ((Σ (Basis Q (ℓ B)) λ y → ¬ (Grade.A Q (ℓ B) u i y y ≈R 0#R)) ×
   (Σ (Basis Q (ℓ B)) λ z → ¬ (Grade.B Q (ℓ B) u i z z ≈R 0#R)))
interior-witnesses B u i nz =
  binomial-bracket B , nonzero (0<ℓ B) (ℓ<Q B) u i nz
