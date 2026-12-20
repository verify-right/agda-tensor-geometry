{-# OPTIONS --safe --without-K #-}
-- Q = 2: the only interior degree is ℓ = 1, and degree-bracket finds it
-- from t = 1 (a = b = 1). Both the binomial bracket and the fermionic
-- nonvanishing witnesses are produced at this same ℓ.
module Arithmetic.DegreeInteriorExample where

open import Data.Nat.Base using (ℕ; _≤_)
open import Data.Nat.Properties using (≤ᵇ⇒≤)
open import Data.Integer.Base using (ℤ; +_)
open import Data.Integer.Properties using (+-*-commutativeRing)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Product.Base using (_,_; proj₁; proj₂)
open import Relation.Nullary using (¬_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

open import Arithmetic.DegreeBracket using (Bracket; degree-bracket)
open import Arithmetic.DegreeInterior +-*-commutativeRing
open import Arithmetic.FermionSplit +-*-commutativeRing using (module Grade)

private
  le : ∀ m n → _ → m ≤ n
  le = ≤ᵇ⇒≤

  two : Bracket 2 1 1
  two = degree-bracket (le 2 2 _) (le 1 2 _) (le 1 2 _)

ℓ-is-1 : Bracket.ℓ two ≡ 1
ℓ-is-1 = refl

u : Fin 2 → ℤ
u zero    = + 3
u (suc zero) = + 5

nz : ¬ (u zero ≡ + 0)
nz ()

-- The same Bracket at Q = 2 supplies the binomial estimates and the
-- nonvanishing witnesses, both at degree ℓ = 1.
witnesses = interior-witnesses two u zero nz

-- The A-channel witness basis is the state with mode 0 vacant, i.e.
-- Basis 2 1 index `suc zero`, and it evaluates to u 0 = 3.
A-witness-basis : proj₁ (proj₁ (proj₂ witnesses)) ≡ suc zero
A-witness-basis = refl

A-witness-value : Grade.A 2 1 u zero (suc zero) (suc zero) ≡ + 3
A-witness-value = refl
