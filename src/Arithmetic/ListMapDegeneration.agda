{-# OPTIONS --safe --without-K #-}
-- Division-free specialization to the list polynomials of Arithmetic.Bini.
-- A ring is required by Polynomial.ListRing. No nodes or inverses enter.
open import Algebra.Bundles using (CommutativeRing)
module Arithmetic.ListMapDegeneration {c ℓ} (R : CommutativeRing c ℓ) where

open CommutativeRing R hiding (zero)
open import Data.Nat.Base using (zero; suc)
open import Data.List.Base using ([]; _∷_)
import Polynomial.ListRing R as B
open B using (Poly; coeff; const; _*ₚ_; at; coeff-*-cons; _≈ₚ_)
import Tensor.Coefficients as Coeff
import Arithmetic.MapDegeneration as Maps

private
  P = CommutativeRing.commutativeSemiring B.polyRing

  rest : Poly → Poly
  rest [] = []
  rest (_ ∷ p) = p

  constant : ∀ a q i → coeff (const a *ₚ q) i ≈ a * coeff q i
  constant a q i = trans (at (B.*-comm (const a) q) i)
    (trans (at (B.*-const q a) i) (B.coeff-· a q i))

  next : ∀ p i → coeff (rest p) i ≈ coeff p (suc i)
  next [] i = refl
  next (_ ∷ p) i = refl

  start : ∀ p q → coeff (p *ₚ q) 0 ≈ coeff p 0 * coeff q 0
  start [] q = sym (zeroˡ _)
  start (a ∷ p) q = trans (coeff-*-cons a p q zero) (+-identityʳ _)

  step : ∀ p q i → coeff (p *ₚ q) (suc i) ≈ coeff p 0 * coeff q (suc i) + coeff (rest p *ₚ q) i
  step [] q i = sym (trans (+-identityʳ _) (zeroˡ _))
  step (a ∷ p) q i = coeff-*-cons a p q (suc i)

laws : Coeff.Laws commutativeSemiring P
laws = record
  { coeff = coeff
  ; tail = rest
  ; X = B.X
  ; C = const
  ; respect = at
  ; nil = λ _ → refl
  ; plus = B.coeff-+
  ; constant = constant
  ; next = next
  ; start = start
  ; step = step
  ; shift₀ = λ q → at (B.shift-* (const 1#) q) 0
  ; shift = λ q i → trans (at (B.shift-* (const 1#) q) (suc i)) (at (B.*-identityˡ q) i)
  ; unit = refl
  }

one : const 1# ≈ₚ CommutativeRing.1# B.polyRing
one = B.≈-refl

mul : ∀ a b → const (a * b) ≈ₚ (const a *ₚ const b)
mul a b = B.coeffs proof
  where
  proof : ∀ n → coeff (const (a * b)) n ≈ coeff (const a *ₚ const b) n
  proof zero = sym (constant a (const b) zero)
  proof (suc i) = sym (trans (constant a (const b) (suc i)) (zeroʳ a))

open Maps.Powers commutativeSemiring P laws one mul public using (restrict)
