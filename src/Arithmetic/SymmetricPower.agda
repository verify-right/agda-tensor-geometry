{-# OPTIONS --safe --without-K #-}
-- Coefficient matrix of binary homogeneous polynomial substitution.
--
-- A 2×2 matrix A = [a b; c d] over ℤ acts on binary forms of degree n by x ↦ a·x + c·y, y ↦ b·x + d·y.
-- Dehomogenize with t = y/x: the monomial x^(n−j) y^j becomes t^j, and its image is
--     ℓx^(n−j) · ℓy^j,     ℓx = a + c·t,  ℓy = b + d·t,
-- a polynomial of degree ≤ n. `sym n A` is the (n+1)×(n+1) matrix whose column j holds its coefficients
-- (row i = coefficient of t^i). Polynomials are lists of coefficients, lowest degree first.
-- For n = 1 this is A; for A = [1 1; 0 1] it is Pascal's triangle (`pascal`).
-- Numerical checks of det (Symⁿ A) = (det A)^(n(n+1)/2) for n = 2, 3 are in `Arithmetic.SymmetricPowerExample`.
-- Identity, composition, triangularity and the determinant identity are not proved here.
module Arithmetic.SymmetricPower where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _∸_)
open import Data.Fin.Base using (Fin; toℕ) renaming (zero to fz; suc to fs)
open import Data.List.Base using (List; []; _∷_; map)
open import Data.Integer.Base as ℤ using (ℤ; +_)
import Data.Integer.Properties as ZP
open import Algebra.Bundles using (CommutativeRing)
open import Matrix.Base (CommutativeRing.semiring ZP.+-*-commutativeRing) using (Matrix)

Poly : Set
Poly = List ℤ

scale : ℤ → Poly → Poly
scale c = map (c ℤ.*_)

add : Poly → Poly → Poly
add [] g = g
add f [] = f
add (a ∷ f) (b ∷ g) = (a ℤ.+ b) ∷ add f g

mul : Poly → Poly → Poly
mul [] g = []
mul (a ∷ f) g = add (scale a g) (+ 0 ∷ mul f g)

-- (p + q·t)ⁿ.
linPow : ℤ → ℤ → ℕ → Poly
linPow p q zero = + 1 ∷ []
linPow p q (suc k) = mul (p ∷ q ∷ []) (linPow p q k)

-- Coefficient i, zero past the end.
nth : Poly → ℕ → ℤ
nth [] _ = + 0
nth (a ∷ f) zero = a
nth (a ∷ f) (suc i) = nth f i

-- Column j of Symⁿ A.
column : ∀ n → Matrix 2 2 → ℕ → Poly
column n A j = mul (linPow (A fz fz) (A fs′ fz) (n ∸ j)) (linPow (A fz fs′) (A fs′ fs′) j)
  where fs′ = fs fz

sym : ∀ n → Matrix 2 2 → Matrix (suc n) (suc n)
sym n A i j = nth (column n A (toℕ j)) (toℕ i)
