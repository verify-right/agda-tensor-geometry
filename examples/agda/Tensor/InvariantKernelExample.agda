{-# OPTIONS --safe --without-K #-}
-- Characteristic 2 counterexample to the derivative criterion for SL-invariance (a = 2, d = 4).
--
-- T is the sum of the four words with exactly one letter 1 (letter `zero`) and three letters 2
-- (letter `suc zero`). Its coefficients are 0 or 1. Reduced modulo 2:
--   * every coefficient of e_{12} T and e_{21} T is even (`E01-even`, `E10-even`, checked on all
--     16 words): over a field of characteristic 2, e_{ij} T = 0 for i ≠ j;
--   * T is not weight-balanced: T(1,2,2,2) = 1 but the letter counts are 1 and 3 (`T-unbalanced`).
-- Hence the conclusion of `Tensor.InvariantWeight.weight-balanced` fails over characteristic 2:
-- the hypothesis e_{ij} T = 0 does not imply the weight condition when char K ≤ d. (The torus
-- element diag(t, t⁻¹) scales T by t⁻², so T is not SL-fixed; this step is not formalized here.)
-- Over ℤ (characteristic 0) the operators do not kill T: `E01-not-zero`.
-- Source: corrected characteristic restrictions for I-Ker, Chen–Yuan, arXiv:2611.28474v2
-- (theorem numbers not checked here).
module Tensor.InvariantKernelExample where

open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Fin.Properties using (_≟_)
open import Data.Vec.Base using (_∷_; [])
open import Data.Integer.Base as ZB using (ℤ; +_; _+_)
import Data.Integer.Properties as Z
open import Data.Product.Base using (Σ; _,_)
open import Data.Bool.Base using (Bool; true; false; if_then_else_)
open import Relation.Nullary using (¬_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

open import Tensor.WordBasis using (Word)
open import Tensor.InvariantWeight using (E; cnt)

T : Word 2 4 → ℤ
T w = if ⌊ cnt zero w Z.≟ + 1 ⌋ then + 1 else + 0
  where open import Relation.Nullary.Decidable using (⌊_⌋)

Even : ℤ → Set
Even n = Σ ℤ (λ m → n ≡ m + m)

E01-even : ∀ w → Even (E zero (suc zero) T w)
E10-even : ∀ w → Even (E (suc zero) zero T w)
E01-even (zero ∷ zero ∷ zero ∷ zero ∷ []) = + 0 , refl
E01-even (zero ∷ zero ∷ zero ∷ (suc zero) ∷ []) = + 0 , refl
E01-even (zero ∷ zero ∷ (suc zero) ∷ zero ∷ []) = + 0 , refl
E01-even (zero ∷ zero ∷ (suc zero) ∷ (suc zero) ∷ []) = + 1 , refl
E01-even (zero ∷ (suc zero) ∷ zero ∷ zero ∷ []) = + 0 , refl
E01-even (zero ∷ (suc zero) ∷ zero ∷ (suc zero) ∷ []) = + 1 , refl
E01-even (zero ∷ (suc zero) ∷ (suc zero) ∷ zero ∷ []) = + 1 , refl
E01-even (zero ∷ (suc zero) ∷ (suc zero) ∷ (suc zero) ∷ []) = + 0 , refl
E01-even ((suc zero) ∷ zero ∷ zero ∷ zero ∷ []) = + 0 , refl
E01-even ((suc zero) ∷ zero ∷ zero ∷ (suc zero) ∷ []) = + 1 , refl
E01-even ((suc zero) ∷ zero ∷ (suc zero) ∷ zero ∷ []) = + 1 , refl
E01-even ((suc zero) ∷ zero ∷ (suc zero) ∷ (suc zero) ∷ []) = + 0 , refl
E01-even ((suc zero) ∷ (suc zero) ∷ zero ∷ zero ∷ []) = + 1 , refl
E01-even ((suc zero) ∷ (suc zero) ∷ zero ∷ (suc zero) ∷ []) = + 0 , refl
E01-even ((suc zero) ∷ (suc zero) ∷ (suc zero) ∷ zero ∷ []) = + 0 , refl
E01-even ((suc zero) ∷ (suc zero) ∷ (suc zero) ∷ (suc zero) ∷ []) = + 0 , refl
E10-even (zero ∷ zero ∷ zero ∷ zero ∷ []) = + 0 , refl
E10-even (zero ∷ zero ∷ zero ∷ (suc zero) ∷ []) = + 0 , refl
E10-even (zero ∷ zero ∷ (suc zero) ∷ zero ∷ []) = + 0 , refl
E10-even (zero ∷ zero ∷ (suc zero) ∷ (suc zero) ∷ []) = + 0 , refl
E10-even (zero ∷ (suc zero) ∷ zero ∷ zero ∷ []) = + 0 , refl
E10-even (zero ∷ (suc zero) ∷ zero ∷ (suc zero) ∷ []) = + 0 , refl
E10-even (zero ∷ (suc zero) ∷ (suc zero) ∷ zero ∷ []) = + 0 , refl
E10-even (zero ∷ (suc zero) ∷ (suc zero) ∷ (suc zero) ∷ []) = + 0 , refl
E10-even ((suc zero) ∷ zero ∷ zero ∷ zero ∷ []) = + 0 , refl
E10-even ((suc zero) ∷ zero ∷ zero ∷ (suc zero) ∷ []) = + 0 , refl
E10-even ((suc zero) ∷ zero ∷ (suc zero) ∷ zero ∷ []) = + 0 , refl
E10-even ((suc zero) ∷ zero ∷ (suc zero) ∷ (suc zero) ∷ []) = + 0 , refl
E10-even ((suc zero) ∷ (suc zero) ∷ zero ∷ zero ∷ []) = + 0 , refl
E10-even ((suc zero) ∷ (suc zero) ∷ zero ∷ (suc zero) ∷ []) = + 0 , refl
E10-even ((suc zero) ∷ (suc zero) ∷ (suc zero) ∷ zero ∷ []) = + 0 , refl
E10-even ((suc zero) ∷ (suc zero) ∷ (suc zero) ∷ (suc zero) ∷ []) = + 2 , refl

w₀ : Word 2 4
w₀ = zero ∷ suc zero ∷ suc zero ∷ suc zero ∷ []

T-unbalanced : ¬ (cnt zero w₀ ≡ cnt (suc zero) w₀)
T-unbalanced ()

T-nonzero : T (zero ∷ suc zero ∷ suc zero ∷ suc zero ∷ []) ≡ + 1
T-nonzero = refl

-- over ℤ the coefficient at (1,1,2,2) of e₁₂ T is 2, not 0
E01-not-zero : E zero (suc zero) T (zero ∷ zero ∷ suc zero ∷ suc zero ∷ []) ≡ + 2
E01-not-zero = refl
