{-# OPTIONS --safe --without-K #-}
-- Power sums over 𝔽_p on `Fin p`: Σ_{θ∈𝔽_p} θ^m = 0 for m < p − 1, and the constant term of a polynomial with fewer than p
-- coefficients is minus the sum of its values on the nonzero elements,
--     f(0) = −Σ_{θ∈𝔽_p^×} f(θ)          (length f < p).
-- This is the identity (13.4) of the finite-field lemma used by Kopparty–Moshkovitz–Zuiddam (Lemma 13.5 setup), for the
-- prime field. It is an instance of `Polynomial.PowerSum` (agda-polynomial-algebra), applied to the enumeration
-- `i ↦ reduce i = i·1` of `Arithmetic.FinPrimeField`; the hypotheses `reduce-suc`, `reduce-p`, `reduce-nonzero` and `inverse` are
-- the field facts it needs. Nodes are `reduce 1, …, reduce (p−1)`, so `sumN (p−1) (λ i → f (reduce (i+1)))` is the sum over 𝔽_p^×.
-- Proved here for 𝔽_p only; for 𝔽_q with q = p^r the same argument needs an enumeration of 𝔽_q by additions of 1 and a basis.
open import Data.Nat.Base using (ℕ; suc; _<_; pred)
open import Data.Nat.Primality using (Prime)
open import Modular.Base using (modulus)
module Arithmetic.FinPrimeFieldPowerSum (k : ℕ) (prime : Prime (modulus k)) where

open import Algebra.Bundles using (CommutativeRing)
open import Data.List.Base using (List; length)
open import Level using (0ℓ)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
import Algebra.Properties.Group as GroupProps
import Arithmetic.FinPrimeField k prime as FP
open FP using (F; _⊕_; _⊗_; ⊖_; 𝟘; 𝟙; reduce)

𝔽 : CommutativeRing 0ℓ 0ℓ
𝔽 = record
  { Carrier = F ; _≈_ = _≡_ ; _+_ = _⊕_ ; _*_ = _⊗_ ; -_ = ⊖_ ; 0# = 𝟘 ; 1# = 𝟙
  ; isCommutativeRing = FP.isCommutativeRing }

p : ℕ
p = modulus k

open import Polynomial.BoundedSum 𝔽 public using (sumN)
open import Polynomial.ListRing 𝔽 public using (eval)
import Polynomial.PowerSum 𝔽 p reduce refl FP.reduce-suc FP.reduce-p
  (λ m 0<m m<p → FP.inverse (reduce m) (FP.reduce-nonzero m 0<m m<p)) as PS
open PS public using (S; power-sum; sum-eval; value-at-0)

private
  open module G = GroupProps (CommutativeRing.+-group 𝔽) using (inverseˡ-unique)

-- f(0) = −Σ_{θ∈𝔽_p^×} f(θ) for f with fewer than p coefficients.
constant-term : ∀ f → length f < p → eval f 𝟘 ≡ ⊖ sumN (pred p) (λ i → eval f (reduce (suc i)))
constant-term f lt = inverseˡ-unique _ _ (value-at-0 f lt)
