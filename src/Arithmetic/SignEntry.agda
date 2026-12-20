{-# OPTIONS --safe --without-K #-}
-- Sign-restricted local maps do not increase entry size beyond the entrywise ℓ₁ norm.
--
-- For an integer tensor T, `abs-sum T` is the entrywise ℓ₁ norm ‖T‖₁ = Σ_i ∣T(i)∣. It recurses over the
-- shape exactly like `Tensor.Finite.act`: a 0-leg tensor contributes ∣T tt∣, and a tensor with first leg of
-- dimension d sums the norms of its d slices `tail-at T i`. The outer sum is the standard library
-- `Algebra.Properties.Semiring.Sum.sum` over the semiring ℕ, so lemmas about that fold (for example
-- `Matrix.Kronecker.sum-combine`) apply to it directly. Other modules bounding ℓ₁ norms of integer tensors
-- should reuse `abs-sum` rather than define another norm.
--
-- If every matrix of a family As has entries of absolute value at most 1 (`UnitMaps As`), then every entry of
-- act As T has absolute value at most ‖T‖₁ (`sign-entry`). Proof: by induction on the legs, using the
-- triangle inequality for each finite sum (`abs-sum-le`, built from `bound-+`) and ∣a·b∣ ≤ ∣b∣ for ∣a∣ ≤ 1
-- (`bound-*`). The entries of A may be any integers in {−1, 0, 1}.
-- Source: T. Eto, The Integers We Thought We Knew, v1, proof of Theorem 4.3, step E3,
-- https://hexagonmath.org/pdf/2612.04265v1#page=15 . This module states the finite integral estimate.
module Arithmetic.SignEntry where

open import Algebra.Bundles using (CommutativeRing)
open import Data.Nat.Base as ℕ using (ℕ; _≤_; _+_; _*_)
import Data.Nat.Properties as NP
open import Data.Integer.Base using (ℤ; ∣_∣) renaming (_*_ to _*ᶻ_)
import Data.Integer.Properties as ZP
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.List.Base using ([]; _∷_)
open import Data.Product.Base using (_×_; _,_)
open import Data.Unit.Base using (⊤; tt)
open import Tensor.Finite (CommutativeRing.commutativeSemiring ZP.+-*-commutativeRing)
  using (Tensor; Maps; []; _∷_; Matrix; act; tail-at; sum; Shape)
open import Algebra.Properties.Semiring.Sum NP.+-*-semiring public using () renaming (sum to sumℕ)
open import Arithmetic.HeightCalculus using (Bound; bound-+; bound-*)

-- Entrywise ℓ₁ norm of an integer tensor (shared definition).
abs-sum : ∀ {ds : Shape} → Tensor ds → ℕ
abs-sum {[]}     T = ∣ T tt ∣
abs-sum {d ∷ ds} T = sumℕ {d} (λ i → abs-sum (tail-at T i))

-- Triangle inequality for a finite integer sum.
abs-sum-le : ∀ n (f : Fin n → ℤ) → Bound (sumℕ {n} (λ i → ∣ f i ∣)) (sum {n} f)
abs-sum-le ℕ.zero    f = ℕ.z≤n
abs-sum-le (ℕ.suc n) f = bound-+ (f zero) (sum {n} (λ i → f (suc i))) NP.≤-refl (abs-sum-le n (λ i → f (suc i)))

sumℕ-mono : ∀ n {f g : Fin n → ℕ} → (∀ i → f i ≤ g i) → sumℕ {n} f ≤ sumℕ {n} g
sumℕ-mono ℕ.zero    le = ℕ.z≤n
sumℕ-mono (ℕ.suc n) le = NP.+-mono-≤ (le zero) (sumℕ-mono n (λ i → le (suc i)))

-- Every matrix of the family has entries of absolute value at most 1.
UnitMatrix : ∀ {e d} → Matrix e d → Set
UnitMatrix A = ∀ j i → Bound 1 (A j i)

UnitMaps : ∀ {es ds} → Maps es ds → Set
UnitMaps []       = ⊤
UnitMaps (A ∷ As) = UnitMatrix A × UnitMaps As

-- ∣a · b∣ ≤ c when ∣a∣ ≤ 1 and ∣b∣ ≤ c.
unit-scale : ∀ {c} a b → Bound 1 a → Bound c b → Bound c (a *ᶻ b)
unit-scale {c} a b ha hb = NP.≤-trans (bound-* a b ha hb) (NP.≤-reflexive (NP.*-identityˡ c))

-- Each output entry of a sign-restricted local action is bounded by the input ℓ₁ norm.
sign-entry : ∀ {es ds} (As : Maps es ds) → UnitMaps As → (T : Tensor ds) → ∀ js → Bound (abs-sum T) (act As T js)
sign-entry []                  _          T tt       = NP.≤-refl
sign-entry (_∷_ {d = d} A As) (hA , hAs) T (j , js) =
  NP.≤-trans (abs-sum-le d (λ i → A j i *ᶻ act As (tail-at T i) js))
             (sumℕ-mono d (λ i → unit-scale (A j i) _ (hA j i) (sign-entry As hAs (tail-at T i) js)))
