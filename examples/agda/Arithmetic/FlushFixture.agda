{-# OPTIONS --safe --without-K #-}
-- A concrete block system for `Arithmetic.FlushBasisPrime` over 𝔽₅ with d = 2.
--
-- Two blocks of rank 1. Block i has the coordinate functional qᵢ v = v i, the dual vector eᵢ and the payload Pᵢ,
-- and Mᵢ v = qᵢ(v)·Pᵢ, so the relative factorization holds with remainder e = 0. Here Σ rᵢ = 2 and c₊ = 2 < 5 = p.
module Arithmetic.FlushFixture where

open import Data.Nat.Base using (ℕ; zero; suc; s≤s; z≤n; _<_; _≤_)
open import Data.Nat.Primality using (Prime; prime?)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Product.Base using (_,_)
open import Data.Empty using (⊥-elim)
open import Level using (0ℓ)
open import Relation.Nullary.Decidable using (toWitness)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Algebra.Bundles using (CommutativeRing)
open import Algebra.Module.Bundles using (LeftModule; Module)

prime5 : Prime 5
prime5 = toWitness {a? = prime? 5} _

import Arithmetic.FlushBasisPrime 3 prime5 as P5
import Arithmetic.FinPrimeField 3 prime5 as FP
open FP using (F; 𝟘; 𝟙)
open import Algebra.PointwiseModule P5.𝔽 (Fin 2) using (pointwise)

A : LeftModule (CommutativeRing.ring P5.𝔽) 0ℓ 0ℓ
A = Module.leftModule pointwise

import Data.Fin.Properties as FinP
import Arithmetic.FlushBasis P5.𝔽 2 A FinP._≟_ P5.inv FP.nontrivial (Fin 5) (λ x → x) as FB
import Arithmetic.GreedyIterate P5.𝔽 FB.V FinP._≟_ P5.inv FP.nontrivial (Fin 5) (λ x → x) (Fin 2 → F) as GI
import Arithmetic.GreedyFlushSpan P5.𝔽 FB.V A FinP._≟_ P5.inv FP.nontrivial (Fin 5) (λ x → x) as GF
import Arithmetic.GreedyFlushSharp P5.𝔽 FB.V A FinP._≟_ P5.inv FP.nontrivial (Fin 5) (λ x → x) as GFS
import Arithmetic.BiorthogonalExtension P5.𝔽 FB.V P5.inv as BE

private module Am = LeftModule A

-- Coordinate functionals, dual vectors and payloads.
coord : Fin 2 → (Fin 2 → F) → F
coord i v = v i

coord-lin : ∀ i → BE.Lin (coord i)
coord-lin i = record { q-cong = λ e → e i ; q-add = λ x y → refl ; q-smul = λ a x → refl }

-- Dual vector eᵢ.
unit : Fin 2 → Fin 2 → F
unit zero zero = 𝟙
unit zero (suc zero) = 𝟘
unit (suc zero) zero = 𝟘
unit (suc zero) (suc zero) = 𝟙

-- Payloads: P₀ = (1, 1), P₁ = (1, 0) (any payloads work).
payload : Fin 2 → Fin 2 → F
payload zero _ = 𝟙
payload (suc zero) zero = 𝟙
payload (suc zero) (suc zero) = 𝟘

one : ∀ (s : ℕ) → s < 1 → s ≡ 0
one zero _ = refl
one (suc s) (s≤s ())

-- Two blocks of rank 1.
B : GI.Blocks
B = record
  { n = 2
  ; r = λ _ → 1
  ; q = λ i _ → coord i
  ; z = λ i _ → unit i
  ; P = λ i _ → payload i
  ; lin = λ i _ _ → coord-lin i
  ; dual = λ { zero _ _ → refl ; (suc zero) _ _ → refl }
  ; off = λ i s s′ s<1 s′<1 ne → ⊥-elim (ne (refl-from (one s s<1) (one s′ s′<1)))
  }
  where
    refl-from : ∀ {s s′ : ℕ} → s ≡ 0 → s′ ≡ 0 → s ≡ s′
    refl-from refl refl = refl

-- Number of nonzero blocks.
c₊B : ℕ
c₊B = GFS.c₊ B

-- Mᵢ v = qᵢ(v)·Pᵢ.
M : Fin 2 → (Fin 2 → F) → (Fin 2 → F)
M i v = coord i v Am.*ₗ payload i

LM : ∀ i → GF.LinMap (M i)
LM i = record
  { m-cong = λ {x} {y} e → Am.*ₗ-cong (coord-cong e) Am.≈ᴹ-refl
  ; m-add = λ x y → Am.*ₗ-distribʳ (payload i) (x i) (y i)
  ; m-smul = λ a x → Am.*ₗ-assoc a (x i) (payload i)
  }
  where coord-cong = BE.Lin.q-cong (coord-lin i)

import Arithmetic.FlushState P5.𝔽 A P5.inv as FA

-- Relative factorization with remainder 0, for every choice of greedy blocks bf.
factorization : ∀ {bf} → GF.Factorization B bf M LM
factorization i v = Am.0ᴹ , FA.span0 ,
  Am.≈ᴹ-sym (Am.≈ᴹ-trans (Am.+ᴹ-identityʳ _) (Am.+ᴹ-identityʳ _))
